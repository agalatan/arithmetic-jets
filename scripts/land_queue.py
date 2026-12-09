#!/usr/bin/env python3
"""Serial landing queue for `/land` (AGENTS.md §4).

Landings used to be dispatched as soon as `/land` was accepted. Each run verifies the PR
merged into the trunk it saw at its start, so several concurrent runs invalidated one another
whenever one of them, or a manual merge, moved trunk. This script makes landings take turns.

State lives in labels only, so every command is idempotent and safe to repeat.

* `LAND:<40-hex-sha>` on a PR: queued for landing at exactly that commit. Queue order is the
  time the label was applied, then the PR number.
* `LANDING` on a PR: its landing check is running. At most one PR carries it.

Commands (all need `GH_TOKEN` and `GITHUB_REPOSITORY`):

  land_queue.py enqueue <pr> <sha>           called by land.yml after `/land` is validated
  land_queue.py next                         start the oldest valid queued landing, if idle
  land_queue.py release <pr> <sha> <outcome> called by lean.yml when a landing run ends;
                                             outcome is landed, requeue, dropped or failed

Only routing fields of a PR are read (number, branch, commit, base, labels). Titles, bodies
and comments are never read, and nothing from a PR is executed.
"""

from __future__ import annotations

import datetime as dt
import json
import os
from pathlib import Path
import re
import subprocess
import sys

SCRIPT_DIR = Path(__file__).resolve().parent
LOCK = "LANDING"
PREFIX = "LAND:"
SHA_RE = re.compile(r"[0-9a-f]{40}")
BRANCH_RE = re.compile(r"[A-Za-z0-9._/-]+")
OUTCOMES = ("landed", "requeue", "dropped", "failed")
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
            unqueue(number, old)
    if not already:
        gh("label", "create", label, "--color", "0E8A16",
           "--description", "Queued for landing at this commit", "--force")
        gh("pr", "edit", str(number), "--add-label", label)
    ahead = sum(1 for _, n, _, _ in queued(prs) if n != number)
    note = "already queued" if already else "queued for landing"
    comment(number, f"[jets-ci] `{pr['headRefName']}` at `{sha[:12]}` is {note}. Landings run "
                    f"one at a time, each verified against the trunk it will land on. "
                    f"PRs ahead in the queue: {ahead}.")
    print(f"enqueued PR #{number} at {sha[:12]} ({ahead} ahead)")


def cmd_next() -> None:
    grace = int(os.environ.get("LAND_LOCK_GRACE_SECONDS", "180"))
    prs = open_prs()
    for pr in prs:
        if LOCK not in label_names(pr):
            continue
        number, branch = pr["number"], pr["headRefName"]
        runs = json.loads(gh(
            "run", "list", "--workflow", "lean.yml", "--event", "workflow_dispatch",
            "--branch", branch, "--limit", "30", "--json", "status,conclusion", check=False) or "[]")
        if any(run["status"] != "completed" for run in runs):
            print(f"busy: landing check for PR #{number} is running")
            return
        stamp = label_time(number, LOCK)
        if stamp:
            age = (now() - dt.datetime.fromisoformat(stamp.replace("Z", "+00:00"))).total_seconds()
            if age < grace:
                print(f"busy: PR #{number} was started {int(age)}s ago")
                return
        gh("pr", "edit", str(number), "--remove-label", LOCK, check=False)
        pr["labels"] = [lbl for lbl in pr["labels"] if lbl["name"] != LOCK]
        if runs and runs[0].get("conclusion") == "success":
            # Its check passed but it is still open, and no `release` job reported. That is a
            # branch cut before the queue existed whose check lost a race with trunk. It keeps
            # its place; the checks below decide whether it may be started again.
            print(f"reaped stale landing lock on PR #{number}: kept in the queue")
            continue
        # The run failed, was cancelled or never started, and nothing reported: clear it out.
        for label in queue_labels(pr):
            unqueue(number, label)
        pr["labels"] = [lbl for lbl in pr["labels"] if not lbl["name"].startswith(PREFIX)]
        comment(number, "[jets-ci] The landing check for this PR ended without landing it and "
                        "without reporting why. It was removed from the landing queue. "
                        "Comment `/land <agent-id>` again once it is ready.")
        print(f"reaped stale landing lock on PR #{number}")

    trunk_name = trunk()
    for _, number, pr, label in queued(prs):
        sha = label[len(PREFIX):]
        why = refusal(pr, label, trunk_name)
        if why:
            unqueue(number, label)
            comment(number, f"[jets-ci] Removed from the landing queue: {why}. "
                            "Comment `/land <agent-id>` again once it is ready.")
            print(f"dropped PR #{number}: {why}")
            continue
        branch = pr["headRefName"]
        reviewer = reviewer_for(branch, sha)
        gh("label", "create", LOCK, "--color", "FBCA04",
           "--description", "Landing check in progress", "--force")
        gh("pr", "edit", str(number), "--add-label", LOCK)
        gh("workflow", "run", "lean.yml", "--ref", branch,
           "-f", "land=true", "-f", f"pr={number}", "-f", f"sha={sha}")
        comment(number, f"[jets-ci] Landing `{branch}` at `{sha[:12]}` (approved by "
                        f"`{reviewer}`): verifying the tree merged into `{trunk_name}`. "
                        f"`{trunk_name}` advances only if every verification gate passes; "
                        "follow progress under Actions → Lean 4 & Manuscript Verification.")
        print(f"started landing PR #{number} at {sha[:12]}")
        return
    print("idle: landing queue is empty")


def cmd_release(number: int, sha: str, outcome: str) -> None:
    if not SHA_RE.fullmatch(sha) or outcome not in OUTCOMES:
        raise SystemExit("release needs <pr> <40-hex-sha> <landed|requeue|dropped|failed>")
    gh("pr", "edit", str(number), "--remove-label", LOCK, check=False)
    if outcome != "requeue":
        unqueue(number, PREFIX + sha)
    if outcome == "failed":
        url = os.environ.get("CHECK_URL", "")
        comment(number, f"[jets-ci] The landing check at `{sha[:12]}` did not pass"
                        f"{' (' + url + ')' if url else ''}. Removed from the landing queue. "
                        "Fix the branch, get the new commit reviewed and comment "
                        "`/land <agent-id>` again.")
    elif outcome == "dropped":
        url = os.environ.get("CHECK_URL", "")
        comment(number, f"[jets-ci] The landing check at `{sha[:12]}` passed but the PR was "
                        f"not landed{' (see ' + url + ' for the reason)' if url else ''}. "
                        "Removed from the landing queue. Comment `/land <agent-id>` again "
                        "once it is ready.")
    elif outcome == "requeue":
        print(f"PR #{number} keeps its place: trunk moved during its landing check")
    gh("workflow", "run", "land.yml", "--ref", trunk(), check=False)
    print(f"released PR #{number} ({outcome})")


def main(argv: list[str]) -> int:
    if len(argv) == 3 and argv[0] == "enqueue" and argv[1].isdigit():
        cmd_enqueue(int(argv[1]), argv[2])
    elif argv == ["next"]:
        cmd_next()
    elif len(argv) == 4 and argv[0] == "release" and argv[1].isdigit():
        cmd_release(int(argv[1]), argv[2], argv[3])
    else:
        sys.stderr.write(__doc__ or "")
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
