#!/usr/bin/env python3
"""Landing queue and landing trains for `/land` (AGENTS.md §4).

Landings used to be dispatched as soon as `/land` was accepted. Each run verifies the PR
merged into the trunk it saw at its start, so several concurrent runs invalidated one another
whenever one of them, or a manual merge, moved trunk. This script makes landings take turns,
and lets the PRs at the head of the queue travel together: one verification run merges up to
`LAND_TRAIN_MAX` (default 6) queued PRs into trunk, checks the merged tree once, and lands
them with one push.

State lives in labels only, so every command is idempotent and safe to repeat.

* `LAND:<40-hex-sha>` on a PR: queued for landing at exactly that commit. Queue order is the
  time the label was applied, then the PR number.
* `LANDING` on a PR: it is a member of the landing train whose check is running. Only one
  train runs at a time.
* `LAND-SOLO` on a PR: it travels alone. Set on every member of a train of two or more whose
  check failed, so that the retries show which member fails. Removed when the PR lands or
  leaves the queue.

The landing run is a `lean.yml` run dispatched on trunk, so it always uses trunk's version of
the workflow. Ordinary trunk verification is dispatched on the same branch; a landing run is
told apart by its run title, which starts with `Landing train ` and lists its members.

Commands (all need `GH_TOKEN` and `GITHUB_REPOSITORY`):

  land_queue.py enqueue <pr> <sha>           called by land.yml after `/land` is validated
  land_queue.py next                         start the next landing train, if none is running
  land_queue.py release-train <train> <verify-result> <outcomes> <plan-file>
                                             called by lean.yml when a landing run ends.
                                             <train> is `<pr>:<sha>,...` as dispatched;
                                             <outcomes> is `<pr>:<outcome>,...` from
                                             land_ready.sh (may be empty); <plan-file> holds
                                             the `<pr>:<sha>:<status>` lines written by
                                             land_train_merge.sh (may be missing)
  land_queue.py release <pr> <sha> <outcome> the same for a single PR, kept for landing runs
                                             started by an older lean.yml; outcome is landed,
                                             requeue, dropped or failed

Only routing fields of a PR are read (number, branch, commit, base, labels). Titles, bodies
and comments are never read, and nothing from a PR is executed.
"""

from __future__ import annotations

import datetime as dt
import functools
import json
import os
from pathlib import Path
import re
import subprocess
import sys

SCRIPT_DIR = Path(__file__).resolve().parent
LOCK = "LANDING"
SOLO = "LAND-SOLO"
PREFIX = "LAND:"
RUN_TITLE = "Landing train "
SHA_RE = re.compile(r"[0-9a-f]{40}")
BRANCH_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9._/-]*")
TRAIN_RE = re.compile(r"[0-9]+:[0-9a-f]{40}(,[0-9]+:[0-9a-f]{40})*")
PLAN_RE = re.compile(r"([0-9]+):([0-9a-f]{40}):(merged|skipped-[a-z-]+)")
OUTCOMES = ("landed", "requeue", "dropped", "failed")
SKIP_REASONS = {
    "skipped-moved": "its head moved after it was queued",
    "skipped-invalid": "it is no longer an open pull request of this repository",
    "skipped-conflict": "it does not merge cleanly into trunk (see the conflict notice)",
}
PR_FIELDS = ("number,headRefName,headRefOid,baseRefName,isDraft,isCrossRepository,labels,"
             "mergeable")


def repo() -> str:
    return os.environ["GITHUB_REPOSITORY"]


def gh(*args: str, check: bool = True) -> str:
    res = subprocess.run(["gh", *args], text=True, capture_output=True)
    if res.returncode != 0:
        if check:
            sys.stderr.write(res.stderr)
            raise SystemExit(f"gh {' '.join(args[:3])} failed")
        return ""
    return res.stdout


def bash_helper(snippet: str, *argv: str) -> tuple[int, str]:
    res = subprocess.run(
        ["bash", "-c", f'source "{SCRIPT_DIR / "agent_ids.sh"}"; {snippet}', "land_queue", *argv],
        text=True, capture_output=True,
    )
    return res.returncode, res.stdout.strip()


def trunk() -> str:
    rc, out = bash_helper('detect_trunk_branch "$1"', str(SCRIPT_DIR.parent))
    if rc != 0 or not out:
        raise SystemExit("cannot detect trunk")
    return out


def now() -> dt.datetime:
    fixed = os.environ.get("LAND_QUEUE_NOW")
    if fixed:
        return dt.datetime.fromisoformat(fixed.replace("Z", "+00:00"))
    return dt.datetime.now(dt.timezone.utc)


def open_prs() -> list[dict]:
    return json.loads(gh("pr", "list", "--state", "open", "--limit", "300", "--json", PR_FIELDS))


def label_names(pr: dict) -> list[str]:
    return [lbl["name"] for lbl in pr["labels"]]


def queue_labels(pr: dict) -> list[str]:
    return [n for n in label_names(pr) if n.startswith(PREFIX)]


def label_time(number: int, label: str) -> str:
    """ISO time the label was last applied; empty if unknown."""
    out = gh(
        "api", "--paginate", f"repos/{repo()}/issues/{number}/events?per_page=100",
        "--jq", '.[] | select(.event == "labeled") | "\\(.label.name)\\t\\(.created_at)"',
        check=False,
    )
    stamp = ""
    for line in out.splitlines():
        name, _, when = line.partition("\t")
        if name == label:
            stamp = when
    return stamp


def comment(number: int, body: str) -> None:
    gh("pr", "comment", str(number), "--body", body, check=False)


def unqueue(number: int, label: str) -> None:
    gh("pr", "edit", str(number), "--remove-label", label, check=False)
    gh("label", "delete", label, "--yes", check=False)


def unsolo(number: int) -> None:
    gh("pr", "edit", str(number), "--remove-label", SOLO, check=False)


def leave_queue(pr: dict, label: str) -> None:
    """Remove a listed PR from the queue, with its `LAND-SOLO` mark if it has one."""
    unqueue(pr["number"], label)
    if SOLO in label_names(pr):
        unsolo(pr["number"])
    pr["labels"] = [lbl for lbl in pr["labels"] if lbl["name"] not in (label, SOLO)]


@functools.lru_cache(maxsize=None)
def reviewer_for(branch: str, sha: str) -> str:
    """The independent approver of `sha`, or empty (same rule as land.yml and land_ready.sh)."""
    statuses = gh(
        "api", f"repos/{repo()}/commits/{sha}/statuses?per_page=100",
        "--jq", '.[] | select(.context == "Independent review") | "\\(.state)\\t\\(.description)"',
        check=False,
    )
    author = branch.split("/", 1)[0]
    rc, out = bash_helper(
        '(is_agent_id "$1" || is_agent_kind "$1") && evaluate_independent_reviews "$1" "$2"',
        author, statuses,
    )
    return out if rc == 0 else ""


def refusal(pr: dict, label: str, trunk_name: str) -> str:
    """Why this queued PR cannot be landed now; empty if it can."""
    sha = label[len(PREFIX):]
    names = label_names(pr)
    if not SHA_RE.fullmatch(sha):
        return "its queue label is malformed"
    if not BRANCH_RE.fullmatch(pr["headRefName"]):
        return "its branch name is not a plain ref name"
    if pr["isDraft"]:
        return "it is a draft"
    if pr["isCrossRepository"]:
        return "it comes from a fork"
    if pr["baseRefName"] != trunk_name:
        return f"it targets `{pr['baseRefName']}`, not trunk (`{trunk_name}`)"
    if pr["headRefOid"] != sha:
        return f"its head moved from `{sha[:12]}` to `{pr['headRefOid'][:12]}`"
    for name in names:
        if name in ("RFC", "WIP") or name == "HOLD" or name.startswith("HOLD:"):
            return f"it carries label `{name}`"
    if pr.get("mergeable") == "CONFLICTING":
        return f"it conflicts with `{trunk_name}`; merge `origin/{trunk_name}` into the branch"
    if not reviewer_for(pr["headRefName"], sha):
        return (f"commit `{sha[:12]}` has no unblocked approving `Independent review` "
                "from a different agent family")
    return ""


def queued(prs: list[dict]) -> list[tuple[str, int, dict, str]]:
    rows = []
    for pr in prs:
        for label in queue_labels(pr):
            rows.append((label_time(pr["number"], label) or "9999", pr["number"], pr, label))
    rows.sort(key=lambda row: (row[0], row[1]))
    return rows


def cmd_enqueue(number: int, sha: str) -> None:
    if not SHA_RE.fullmatch(sha):
        raise SystemExit("enqueue needs a 40-hex commit")
    label = PREFIX + sha
    prs = open_prs()
    pr = next((p for p in prs if p["number"] == number), None)
    if pr is None:
        raise SystemExit(f"PR #{number} is not open")
    already = label in label_names(pr)
    for old in queue_labels(pr):
        if old != label:
            # A new commit starts afresh: it may travel in a train again.
            leave_queue(pr, old)
    if not already:
        gh("label", "create", label, "--color", "0E8A16",
           "--description", "Queued for landing at this commit", "--force")
        gh("pr", "edit", str(number), "--add-label", label)
    ahead = sum(1 for _, n, _, _ in queued(prs) if n != number)
    note = "already queued" if already else "queued for landing"
    comment(number, f"[jets-ci] `{pr['headRefName']}` at `{sha[:12]}` is {note}. Queued PRs "
                    f"land in trains of up to {train_max()}, verified together as one tree "
                    f"merged into the trunk they will land on. PRs ahead in the queue: {ahead}.")
    print(f"enqueued PR #{number} at {sha[:12]} ({ahead} ahead)")


def train_max() -> int:
    try:
        return max(1, int(os.environ.get("LAND_TRAIN_MAX", "6")))
    except ValueError:
        return 6


def landing_runs(trunk_name: str, branches: set[str]) -> list[dict] | None:
    """Recent landing runs, newest first; None if they cannot be listed.

    A landing run is a dispatched `lean.yml` run on trunk whose title starts with
    `Landing train ` (its `members` are the `#<pr>` words of the title), or a dispatched run on
    the branch of a locked PR (`members` is None), which is how an older lean.yml landed.
    """
    raw = gh("run", "list", "--workflow", "lean.yml", "--event", "workflow_dispatch",
             "--limit", "60", "--json", "status,conclusion,displayTitle,headBranch", check=False)
    if not raw.strip():
        return None
    runs = []
    for run in json.loads(raw):
        title, branch = run.get("displayTitle") or "", run.get("headBranch") or ""
        if branch == trunk_name:
            if not title.startswith(RUN_TITLE):
                continue                                  # ordinary trunk verification
            run["members"] = {int(word[1:]) for word in title[len(RUN_TITLE):].split()
                              if re.fullmatch(r"#[0-9]+", word)}
        elif branch in branches:
            run["members"] = None
        else:
            continue
        runs.append(run)
    return runs


def reap_stale_locks(locked: list[dict], trunk_name: str) -> bool:
    """Clear `LANDING` labels no landing run stands behind. False if a train may be running."""
    grace = int(os.environ.get("LAND_LOCK_GRACE_SECONDS", "180"))
    runs = landing_runs(trunk_name, {pr["headRefName"] for pr in locked})
    if runs is None:
        print("busy: cannot list the landing runs; trying again later")
        return False
    if any(run["status"] != "completed" for run in runs):
        print("busy: a landing check is running for PR "
              + " ".join(f"#{pr['number']}" for pr in locked))
        return False
    # Just after dispatch the run may not be listed yet: a fresh lock still counts as busy.
    for pr in locked:
        stamp = label_time(pr["number"], LOCK)
        if stamp:
            age = (now() - dt.datetime.fromisoformat(stamp.replace("Z", "+00:00"))).total_seconds()
            if age < grace:
                print(f"busy: PR #{pr['number']} was started {int(age)}s ago")
                return False
    # No landing run is active and every lock is old: no `release` job reported. Each locked
    # PR is judged by the newest landing run it was a member of.
    for pr in locked:
        number, branch = pr["number"], pr["headRefName"]
        mine = next((run for run in runs
                     if (run["members"] is None and run["headBranch"] == branch)
                     or (run["members"] is not None and number in run["members"])), None)
        gh("pr", "edit", str(number), "--remove-label", LOCK, check=False)
        pr["labels"] = [lbl for lbl in pr["labels"] if lbl["name"] != LOCK]
        if mine and mine.get("conclusion") == "success":
            # Its check passed but it is still open, and nothing reported why. It keeps its
            # place; the checks in `next` decide whether it may be started again.
            print(f"reaped stale landing lock on PR #{number}: kept in the queue")
            continue
        # The run failed, was cancelled or never started, and nothing reported: clear it out.
        for label in queue_labels(pr):
            leave_queue(pr, label)
        comment(number, "[jets-ci] The landing check for this PR ended without landing it and "
                        "without reporting why. It was removed from the landing queue. "
                        "Comment `/land <agent-id>` again once it is ready.")
        print(f"reaped stale landing lock on PR #{number}")
    return True


def cmd_next() -> None:
    prs = open_prs()
    trunk_name = trunk()
    locked = [pr for pr in prs if LOCK in label_names(pr)]
    if locked and not reap_stale_locks(locked, trunk_name):
        return

    # Fill the train from the head of the queue. A `LAND-SOLO` PR travels alone.
    limit = train_max()
    train: list[tuple[int, str, dict]] = []
    for _, number, pr, label in queued(prs):
        sha = label[len(PREFIX):]
        why = refusal(pr, label, trunk_name)
        if why:
            leave_queue(pr, label)
            comment(number, f"[jets-ci] Removed from the landing queue: {why}. "
                            "Comment `/land <agent-id>` again once it is ready.")
            print(f"dropped PR #{number}: {why}")
            continue
        solo = SOLO in label_names(pr)
        if solo and train:
            break
        train.append((number, sha, pr))
        if solo or len(train) >= limit:
            break
    if not train:
        print("idle: landing queue is empty")
        return

    members = " ".join(f"#{number}" for number, _, _ in train)
    try:
        gh("label", "create", LOCK, "--color", "FBCA04",
           "--description", "Landing check in progress", "--force")
        for number, _, _ in train:
            gh("pr", "edit", str(number), "--add-label", LOCK)
        # Dispatched on trunk, so the run uses trunk's lean.yml whatever the branches carry.
        gh("workflow", "run", "lean.yml", "--ref", trunk_name, "-f", "land=true",
           "-f", "train=" + ",".join(f"{number}:{sha}" for number, sha, _ in train),
           "-f", f"members={members}")
    except SystemExit:
        for number, _, _ in train:
            gh("pr", "edit", str(number), "--remove-label", LOCK, check=False)
        raise
    for number, sha, pr in train:
        branch = pr["headRefName"]
        others = " ".join(f"#{n}" for n, _, _ in train if n != number)
        company = (f"in a landing train with {others}; the members are merged into "
                   f"`{trunk_name}` in queue order and verified together as one tree"
                   if others else f"verifying the tree merged into `{trunk_name}`")
        comment(number, f"[jets-ci] Landing `{branch}` at `{sha[:12]}` (approved by "
                        f"`{reviewer_for(branch, sha)}`) {company}. "
                        f"`{trunk_name}` advances only if every verification gate passes; "
                        "follow progress under Actions → Lean 4 & Manuscript Verification.")
    print(f"started landing train {members}")


def cmd_release(number: int, sha: str, outcome: str) -> None:
    if not SHA_RE.fullmatch(sha) or outcome not in OUTCOMES:
        raise SystemExit("release needs <pr> <40-hex-sha> <landed|requeue|dropped|failed>")
    gh("pr", "edit", str(number), "--remove-label", LOCK, check=False)
    if outcome != "requeue":
        unqueue(number, PREFIX + sha)
        unsolo(number)
    explain(number, sha, outcome)
    gh("workflow", "run", "land.yml", "--ref", trunk(), check=False)
    print(f"released PR #{number} ({outcome})")


def explain(number: int, sha: str, outcome: str) -> None:
    url = os.environ.get("CHECK_URL", "")
    if outcome == "failed":
        comment(number, f"[jets-ci] The landing check at `{sha[:12]}` did not pass"
                        f"{' (' + url + ')' if url else ''}. Removed from the landing queue. "
                        "Fix the branch, get the new commit reviewed and comment "
                        "`/land <agent-id>` again.")
    elif outcome == "dropped":
        comment(number, f"[jets-ci] The landing check at `{sha[:12]}` passed but the PR was "
                        f"not landed{' (see ' + url + ' for the reason)' if url else ''}. "
                        "Removed from the landing queue. Comment `/land <agent-id>` again "
                        "once it is ready.")
    elif outcome == "requeue":
        print(f"PR #{number} keeps its place in the landing queue")


def cmd_release_train(train: str, verify: str, outcomes_arg: str, plan_path: str) -> None:
    if not TRAIN_RE.fullmatch(train):
        # Nothing to unlock by name. `next` clears stale locks after the grace period.
        gh("workflow", "run", "land.yml", "--ref", trunk(), check=False)
        raise SystemExit("release-train needs <pr>:<40-hex-sha>,... as dispatched")
    members = [(int(car.split(":")[0]), car.split(":")[1]) for car in train.split(",")]

    # Both inputs are data from the same run, read with strict patterns; anything else is
    # ignored, which leaves the member to the cautious defaults below.
    plan: dict[int, str] = {}
    if plan_path and Path(plan_path).is_file():
        for line in Path(plan_path).read_text(encoding="utf-8", errors="replace").splitlines():
            m = PLAN_RE.fullmatch(line.strip())
            if m and (int(m.group(1)), m.group(2)) in members:
                plan[int(m.group(1))] = m.group(3)
    finished: dict[int, str] = {}
    for item in outcomes_arg.split(","):
        m = re.fullmatch(r"([0-9]+):(landed|requeue|dropped)", item.strip())
        if m:
            finished[int(m.group(1))] = m.group(2)

    # Members the gates ran on: everyone not known to have been skipped at the merge step.
    carried = [n for n, _ in members if not plan.get(n, "").startswith("skipped-")]
    listed = {pr["number"]: pr for pr in open_prs()}
    url = os.environ.get("CHECK_URL", "")
    where = f" ({url})" if url else ""
    for number, sha in members:
        status = plan.get(number, "")
        if status == "skipped-train-conflict":
            action = "requeue"
        elif status.startswith("skipped-"):
            action = "skipped"
        elif verify != "success":
            # A gate failed, or the run broke or was cancelled. Members of a train of two or
            # more are tried again one by one; a PR that was checked alone has failed.
            action = "solo" if len(carried) >= 2 else "failed"
        else:
            action = finished.get(number, "dropped")

        gh("pr", "edit", str(number), "--remove-label", LOCK, check=False)
        pr = listed.get(number)
        if pr is not None and PREFIX + sha not in label_names(pr):
            print(f"released PR #{number}: no longer queued at {sha[:12]}")
            continue
        if action == "requeue":
            print(f"released PR #{number} (requeue): it keeps its place in the landing queue")
            continue
        if action == "solo":
            others = " ".join(f"#{n}" for n in carried if n != number)
            gh("label", "create", SOLO, "--color", "D4C5F9",
               "--description", "Lands alone: its landing train failed", "--force", check=False)
            gh("pr", "edit", str(number), "--add-label", SOLO, check=False)
            comment(number, f"[jets-ci] The landing train of this PR with {others} did not "
                            f"pass its checks{where}. The PR stays in the landing queue and "
                            "will be checked again on its own, which shows which member "
                            "fails. Nothing to do unless that check fails too.")
            print(f"released PR #{number} (solo retry)")
            continue
        unqueue(number, PREFIX + sha)
        if pr is None or SOLO in label_names(pr):
            unsolo(number)
        if action == "skipped":
            reason = SKIP_REASONS.get(status, "it could not be merged into the landing train")
            comment(number, f"[jets-ci] Removed from the landing queue at `{sha[:12]}`: "
                            f"{reason}{where}. Comment `/land <agent-id>` again once it "
                            "is ready.")
        else:
            explain(number, sha, action)
        print(f"released PR #{number} ({action})")
    gh("workflow", "run", "land.yml", "--ref", trunk(), check=False)


def main(argv: list[str]) -> int:
    if len(argv) == 3 and argv[0] == "enqueue" and argv[1].isdigit():
        cmd_enqueue(int(argv[1]), argv[2])
    elif argv == ["next"]:
        cmd_next()
    elif len(argv) == 4 and argv[0] == "release" and argv[1].isdigit():
        cmd_release(int(argv[1]), argv[2], argv[3])
    elif len(argv) == 5 and argv[0] == "release-train":
        cmd_release_train(argv[1], argv[2], argv[3], argv[4])
    else:
        sys.stderr.write(__doc__ or "")
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
