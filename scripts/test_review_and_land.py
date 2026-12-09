#!/usr/bin/env python3
"""Comprehensive test suite for review.sh, land_ready.sh, land_push_refusal.sh, and agent_ids.sh.

Runs offline in CI (`python3 scripts/test_review_and_land.py`) using a temporary local bare
`origin.git` repository and a stateful mock `gh` executable to verify:

1. `bash -n` syntax check across all 9 shell scripts in `scripts/`.
2. `approved_reviewer` & `evaluate_independent_reviews` cross-family enforcement (including
   `<kind>-<4hex>` and legacy `<kind>/<topic>` branch owners, self-review rejection, and
   multi-reviewer block precedence).
3. `scripts/review.sh` end-to-end:
   - rejects non-40-hex SHAs, same-family reviewers, and stale commits after branch movement;
   - `hold` places `HOLD:<reviewer-id>` label + signed comment and verifies `OPEN` state;
   - `approve` posts `Independent review` (`success`) on the exact 40-hex SHA and lifts ONLY
     that reviewer's `HOLD:<reviewer-id>` label while preserving another reviewer's hold;
   - post-merge `scripts/review.sh <pr> <sha> approve ...` records post-merge feedback and
     removes `HOLD:<reviewer-id>`.
4. `scripts/land_push_refusal.sh` classification (`other`, `workflow-permission`,
   `workflow-unexplained`).
5. `scripts/land_ready.sh` safety & landing gates:
   - refuses to push when `HOLD:<id>` or `WIP`/`RFC` is present on the PR;
   - refuses to push when `Independent review` is missing or from the same agent family;
   - fast-forwards `origin/main` to the exact verified merge tree, closes `Closes #2`, and
     deletes the landed branch when unheld, green, and independently approved.
6. Landing trains, `scripts/land_train_merge.sh` followed by `scripts/land_ready.sh`:
   - three members land as three merge commits with one push, and trunk's tree is the
     verified tree;
   - members that moved, conflict with trunk, or conflict with a member ahead are skipped
     with the right reason and the rest of the train lands;
   - a hold, a missing review or a moved head on one member after verification blocks the
     whole push (that member `dropped`, the others `requeue`);
   - trunk moving yields `requeue` for all, and a tampered merge-info is rejected.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = ROOT / "scripts"

ALL_SHELL_SCRIPTS = (
    "agent_ids.sh",
    "sync_master.sh",
    "review.sh",
    "land_ready.sh",
    "hold_notice.sh",
    "land_push_refusal.sh",
    "ready_sweep.sh",
    "ready_conflict_notice.sh",
    "land_train_merge.sh",
)

MOCK_GH_SOURCE = r'''#!/usr/bin/env python3
"""Stateful mock `gh` CLI backed by a JSON state file for offline testing."""
import json, os, re, subprocess, sys
from pathlib import Path

state_path = Path(os.environ["MOCK_GH_STATE"])
data = json.loads(state_path.read_text(encoding="utf-8"))

def save():
    state_path.write_text(json.dumps(data, indent=2), encoding="utf-8")

def run_jq(jq_expr: str, obj):
    res = subprocess.run(
        ["jq", "-r", jq_expr],
        input=json.dumps(obj),
        text=True,
        capture_output=True,
        check=True,
    )
    return res.stdout

args = sys.argv[1:]
# Strip global `-R owner/repo` or `--repo owner/repo`
clean = []
i = 0
while i < len(args):
    if args[i] in ("-R", "--repo"):
        i += 2
        continue
    clean.append(args[i])
    i += 1
args = clean

if args[:2] == ["repo", "view"]:
    obj = {
        "nameWithOwner": data["repo"],
        "defaultBranchRef": {"name": data["trunk"]},
    }
    if "--jq" in args:
        sys.stdout.write(run_jq(args[args.index("--jq") + 1], obj))
    else:
        sys.stdout.write(json.dumps(obj))
    sys.exit(0)

if args[:2] == ["label", "create"]:
    lbl = args[2]
    if lbl not in data["repo_labels"]:
        data["repo_labels"].append(lbl)
        save()
    sys.exit(0)

if args[:2] == ["pr", "list"]:
    head = args[args.index("--head") + 1] if "--head" in args else None
    st = args[args.index("--state") + 1].upper() if "--state" in args else "OPEN"
    matches = [
        p for p in data["prs"].values()
        if (head is None or p["headRefName"] == head)
        and (st == "ALL" or p["state"] == st)
    ]
    if "--jq" in args:
        sys.stdout.write(run_jq(args[args.index("--jq") + 1], matches))
    else:
        sys.stdout.write(json.dumps(matches))
    sys.exit(0)

if args[:2] == ["pr", "view"]:
    pr_num = str(args[2])
    pr = data["prs"][pr_num]
    # Test hook: a label that appears on the PR only after it has been read N times.
    late = data.get("late_labels", {}).get(pr_num)
    views = data.setdefault("views", {})
    if late and views.get(pr_num, 0) >= late["after"] and late["label"] not in pr["labels"]:
        pr["labels"].append(late["label"])
    views[pr_num] = views.get(pr_num, 0) + 1
    save()
    obj = {
        "number": int(pr_num),
        "state": pr["state"],
        "isDraft": pr["isDraft"],
        "isCrossRepository": pr.get("isCrossRepository", False),
        "headRefName": pr["headRefName"],
        "headRefOid": pr["headRefOid"],
        "baseRefName": pr["baseRefName"],
        "body": pr.get("body", ""),
        "labels": [{"name": n} for n in pr["labels"]],
        "comments": [{"body": c["body"]} for c in pr["comments"]],
    }
    jq_flag = "--jq" if "--jq" in args else ("-q" if "-q" in args else None)
    if jq_flag:
        sys.stdout.write(run_jq(args[args.index(jq_flag) + 1], obj))
    else:
        sys.stdout.write(json.dumps(obj))
    sys.exit(0)

if args[:2] == ["pr", "edit"]:
    pr_num = str(args[2])
    pr = data["prs"][pr_num]
    if "--add-label" in args:
        lbl = args[args.index("--add-label") + 1]
        if lbl not in pr["labels"]:
            pr["labels"].append(lbl)
    if "--remove-label" in args:
        lbl = args[args.index("--remove-label") + 1]
        pr["labels"] = [x for x in pr["labels"] if x != lbl]
    save()
    sys.exit(0)

if args[:2] == ["pr", "comment"]:
    pr_num = str(args[2])
    body = args[args.index("--body") + 1]
    data["prs"][pr_num]["comments"].append({"body": body, "user": {"id": 777}})
    save()
    sys.exit(0)

if args[:2] == ["issue", "view"]:
    obj = {"comments": [{"body": c["body"]} for c in data["prs"].get(str(args[2]), {}).get("comments", [])]}
    jq_flag = "--jq" if "--jq" in args else "-q"
    sys.stdout.write(run_jq(args[args.index(jq_flag) + 1], obj))
    sys.exit(0)

if args[:2] == ["issue", "comment"]:
    body = args[args.index("--body") + 1]
    data["prs"][str(args[2])]["comments"].append({"body": body, "user": {"id": 777}})
    save()
    sys.exit(0)

if args[:2] == ["issue", "close"]:
    iss_num = str(args[2])
    comment = args[args.index("--comment") + 1] if "--comment" in args else ""
    data["closed_issues"].append({"number": int(iss_num), "comment": comment})
    save()
    sys.exit(0)

if args[:2] == ["workflow", "run"]:
    data["dispatched_workflows"].append(args[2:])
    save()
    sys.exit(0)

if args[0] == "api":
    # Parse flags
    method = "GET"
    fields = {}
    jq_expr = None
    endpoint = None
    idx = 1
    while idx < len(args):
        a = args[idx]
        if a == "--paginate":
            idx += 1
        elif a == "-X":
            method = args[idx + 1]
            idx += 2
        elif a == "-f":
            k, v = args[idx + 1].split("=", 1)
            fields[k] = v
            idx += 2
        elif a in ("--jq", "-q"):
            jq_expr = args[idx + 1]
            idx += 2
        else:
            endpoint = a
            idx += 1
    if endpoint == "user":
        obj = {"id": 777, "login": "agalatan"}
    elif endpoint and "/issues/" in endpoint and endpoint.endswith("/comments?per_page=100"):
        pr_num = re.search(r"/issues/(\d+)/comments", endpoint).group(1)
        # --paginate expects JSON array per page
        obj = data["prs"][pr_num]["comments"]
    elif endpoint and "/statuses/" in endpoint and method == "POST":
        sha = endpoint.rsplit("/statuses/", 1)[1]
        entry = {
            "state": fields["state"],
            "context": fields["context"],
            "description": fields.get("description", ""),
            "target_url": fields.get("target_url", ""),
        }
        data["statuses"].setdefault(sha, []).insert(0, entry)
        save()
        obj = entry
    elif endpoint and "/commits/" in endpoint and "/statuses" in endpoint:
        sha = re.search(r"/commits/([0-9a-f]+)/statuses", endpoint).group(1)
        obj = data["statuses"].get(sha, [])
    else:
        raise RuntimeError(f"Unhandled gh api call: {args}")

    if jq_expr:
        sys.stdout.write(run_jq(jq_expr, obj))
    else:
        sys.stdout.write(json.dumps(obj))
    sys.exit(0)

raise RuntimeError(f"Unhandled mock gh command: {args}")
'''


def run(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    check: bool = True,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        text=True,
        capture_output=True,
        check=check,
    )


def test_shell_syntax() -> None:
    paths = [str(SCRIPTS_DIR / name) for name in ALL_SHELL_SCRIPTS]
    run(["bash", "-n", *paths])


def test_land_comment_agent() -> None:
    parser = 'set -eu; source "$1"; land_comment_agent "$2"'
    for body, expected in [
        ("/land codex-baf6", "codex-baf6"),
        ("/land codex-baf6\r\n\r\n", "codex-baf6"),
        ("/land gemini-cc8d\nsecond line", "gemini-cc8d"),
        ("/land claude-64ee\r\n/land codex-baf6", "claude-64ee"),
        ("/land\r\ncodex-baf6", None),
        ("/land codex-ba\rf6\r\n", None),
        ("/land codex-baf6x\r\n", None),
        ("/landing codex-baf6\r\n", None),
    ]:
        result = subprocess.run(
            ["bash", "-c", parser, "test", str(SCRIPTS_DIR / "agent_ids.sh"), body],
            text=True, capture_output=True, check=False,
        )
        assert result.returncode == (0 if expected else 1), (body, result)
        assert result.stdout == (expected + "\n" if expected else ""), (body, result)


def test_agent_id_review_rules() -> None:
    script = f"""
    set -euo pipefail
    source "{SCRIPTS_DIR / 'agent_ids.sh'}"
    [[ "$(approved_reviewer gemini-cc8d $'success\\t[codex-7f3a] approve: looks solid')" == "codex-7f3a" ]]
    [[ "$(approved_reviewer codex $'success\\t[gemini-cc8d] approve: verified')" == "gemini-cc8d" ]]
    ! approved_reviewer gemini-cc8d $'success\\t[gemini-1234] approve: same family'
    ! approved_reviewer codex-7f3a $'success\\t[codex-9999] approve: same family'
    ! approved_reviewer codex $'success\\t[codex-9999] approve: same family'
    ! approved_reviewer gemini-cc8d $'failure\\t[codex-7f3a] block: bug found'

    # Multi-reviewer precedence: if one independent reviewer approves and another blocks, refuse!
    statuses_blocked=$'failure\\t[claude-b9ee] block: edge case\\nsuccess\\t[codex-7f3a] approve: ok'
    ! evaluate_independent_reviews gemini-cc8d "$statuses_blocked"

    # Re-approval by the same reviewer overrides their earlier block (newest status first):
    statuses_fixed=$'success\\t[claude-b9ee] approve: fixed\\nfailure\\t[claude-b9ee] block: edge case'
    [[ "$(evaluate_independent_reviews gemini-cc8d "$statuses_fixed")" == "claude-b9ee" ]]
    """
    run(["bash", "-c", script])


def test_land_push_refusal() -> None:
    with tempfile.TemporaryDirectory(prefix="aj_refusal_") as tmp:
        repo = Path(tmp) / "repo"
        repo.mkdir()
        run(["git", "init", "-b", "main"], cwd=repo)
        run(["git", "config", "user.name", "Test"], cwd=repo)
        run(["git", "config", "user.email", "test@example.com"], cwd=repo)
        (repo / ".github" / "workflows").mkdir(parents=True)
        (repo / ".github" / "workflows" / "lean.yml").write_text("name: CI\n", encoding="utf-8")
        (repo / "notes.txt").write_text("v1\n", encoding="utf-8")
        run(["git", "add", "."], cwd=repo)
        run(["git", "commit", "-m", "base"], cwd=repo)
        base_sha = run(["git", "rev-parse", "HEAD"], cwd=repo).stdout.strip()

        # Case 1: non-workflow change -> "other"
        (repo / "notes.txt").write_text("v2\n", encoding="utf-8")
        run(["git", "commit", "-am", "non-workflow"], cwd=repo)
        c1 = run(["git", "rev-parse", "HEAD"], cwd=repo).stdout.strip()
        err_perm = Path(tmp) / "err_perm.txt"
        err_perm.write_text(
            " ! [remote rejected] merge-candidate -> main (refusing to allow a GitHub App to create or update workflow `.github/workflows/lean.yml` without `workflows` permission)\n",
            encoding="utf-8",
        )
        out1 = run(
            ["bash", str(SCRIPTS_DIR / "land_push_refusal.sh"), base_sha, c1, str(err_perm)],
            cwd=repo,
        ).stdout.strip()
        assert out1 == "other", out1

        # Case 2: workflow change + permission stderr -> "workflow-permission"
        (repo / ".github" / "workflows" / "lean.yml").write_text("name: CI v2\n", encoding="utf-8")
        run(["git", "commit", "-am", "workflow edit"], cwd=repo)
        c2 = run(["git", "rev-parse", "HEAD"], cwd=repo).stdout.strip()
        out2 = run(
            ["bash", str(SCRIPTS_DIR / "land_push_refusal.sh"), base_sha, c2, str(err_perm)],
            cwd=repo,
        ).stdout.strip()
        assert out2 == "workflow-permission", out2

        # Case 3: workflow change + unrelated stderr -> "workflow-unexplained"
        err_other = Path(tmp) / "err_other.txt"
        err_other.write_text("fatal: remote hung up unexpectedly\n", encoding="utf-8")
        out3 = run(
            ["bash", str(SCRIPTS_DIR / "land_push_refusal.sh"), base_sha, c2, str(err_other)],
            cwd=repo,
        ).stdout.strip()
        assert out3 == "workflow-unexplained", out3


def test_review_and_land_end_to_end() -> None:
    with tempfile.TemporaryDirectory(prefix="aj_land_e2e_") as tmp:
        tmp_dir = Path(tmp)
        bin_dir = tmp_dir / "bin"
        bin_dir.mkdir()
        gh_mock = bin_dir / "gh"
        gh_mock.write_text(MOCK_GH_SOURCE, encoding="utf-8")
        gh_mock.chmod(gh_mock.stat().st_mode | stat.S_IEXEC)

        bare = tmp_dir / "origin.git"
        work = tmp_dir / "work"
        run(["git", "init", "--bare", "-b", "main", str(bare)])
        run(["git", "clone", str(bare), str(work)])
        run(["git", "config", "user.name", "Agent"], cwd=work)
        run(["git", "config", "user.email", "agent@example.com"], cwd=work)

        (work / "scripts").mkdir()
        for name in ALL_SHELL_SCRIPTS:
            shutil.copy2(SCRIPTS_DIR / name, work / "scripts" / name)
        (work / "Theorem.lean").write_text("-- base\n", encoding="utf-8")
        run(["git", "add", "."], cwd=work)
        run(["git", "commit", "-m", "Base commit"], cwd=work)
        run(["git", "push", "-u", "origin", "main"], cwd=work)
        base_sha = run(["git", "rev-parse", "HEAD"], cwd=work).stdout.strip()

        # Create PR branch `gemini-cc8d/new-bound`
        branch = "gemini-cc8d/new-bound"
        run(["git", "checkout", "-b", branch, "origin/main"], cwd=work)
        (work / "Theorem.lean").write_text("-- base\n-- proved bound\n", encoding="utf-8")
        run(["git", "add", "Theorem.lean"], cwd=work)
        run(
            ["git", "commit", "-m", "[gemini] Prove new bound\n\nCloses #2\nAgent-ID: gemini-cc8d"],
            cwd=work,
        )
        run(["git", "push", "origin", branch], cwd=work)
        pr_sha = run(["git", "rev-parse", "HEAD"], cwd=work).stdout.strip()

        # Compute expected merged tree hash
        run(["git", "checkout", "-B", "sim-merge", base_sha], cwd=work)
        run(
            ["git", "merge", "--no-ff", "--no-edit", pr_sha, "-m", f"Merge {branch} (PR #7, landed by [jets-ci])"],
            cwd=work,
        )
        expected_tree = run(["git", "rev-parse", "HEAD^{tree}"], cwd=work).stdout.strip()
        run(["git", "checkout", "main"], cwd=work)

        merge_info = tmp_dir / "merge-info"
        merge_info.write_text(
            f"trunk={base_sha}\nlean=true\nmember=7:{pr_sha}:{base_sha}:{expected_tree}\n",
            encoding="utf-8",
        )

        state_file = tmp_dir / "gh_state.json"
        state = {
            "repo": "agalatan/arithmetic-jets",
            "trunk": "main",
            "repo_labels": ["RFC", "WIP"],
            "prs": {
                "7": {
                    "number": 7,
                    "state": "OPEN",
                    "isDraft": False,
                    "isCrossRepository": False,
                    "headRefName": branch,
                    "headRefOid": pr_sha,
                    "baseRefName": "main",
                    "body": "Closes #2\n\nAgent-ID: gemini-cc8d",
                    "labels": ["HOLD:codex-7f3a"],
                    "comments": [],
                }
            },
            "statuses": {},
            "closed_issues": [],
            "dispatched_workflows": [],
        }
        state_file.write_text(json.dumps(state, indent=2), encoding="utf-8")

        env = dict(os.environ)
        env["PATH"] = f"{bin_dir}:{env['PATH']}"
        env["MOCK_GH_STATE"] = str(state_file)
        env["HOLD_SETTLE_SECONDS"] = "0"
        env["GH_TOKEN"] = "mock-token"
        env["GITHUB_REPOSITORY"] = "agalatan/arithmetic-jets"
        env["GITHUB_SERVER_URL"] = "https://github.com"

        # 1. Same-family review must fail (exit 2)
        rc_same = run(
            ["bash", str(work / "scripts" / "review.sh"), branch, pr_sha, "approve", "gemini-1234", "self"],
            cwd=work,
            env=env,
            check=False,
        )
        assert rc_same.returncode == 2

        # 2. Stale SHA review must fail (exit 3)
        stale_sha = "0" * 40
        rc_stale = run(
            ["bash", str(work / "scripts" / "review.sh"), branch, stale_sha, "approve", "claude-b9ee", "old"],
            cwd=work,
            env=env,
            check=False,
        )
        assert rc_stale.returncode == 3

        # 3. `hold` by claude-b9ee adds `HOLD:claude-b9ee` alongside `HOLD:codex-7f3a`
        run(
            ["bash", str(work / "scripts" / "review.sh"), branch, pr_sha, "hold", "claude-b9ee", "auditing lemmas"],
            cwd=work,
            env=env,
        )
        s_now = json.loads(state_file.read_text(encoding="utf-8"))
        assert "HOLD:claude-b9ee" in s_now["prs"]["7"]["labels"]
        assert "HOLD:codex-7f3a" in s_now["prs"]["7"]["labels"]

        # 4. `approve` by claude-b9ee records status and removes ONLY `HOLD:claude-b9ee`!
        run(
            ["bash", str(work / "scripts" / "review.sh"), branch, pr_sha, "approve", "claude-b9ee", "all proofs sound"],
            cwd=work,
            env=env,
        )
        s_now = json.loads(state_file.read_text(encoding="utf-8"))
        assert "HOLD:claude-b9ee" not in s_now["prs"]["7"]["labels"]
        assert "HOLD:codex-7f3a" in s_now["prs"]["7"]["labels"]

        # 5. Attempt `land_ready.sh` while `HOLD:codex-7f3a` is still active -> MUST NOT push!
        #    (PR and SHA are the legacy way to name a train of one.)
        outputs = tmp_dir / "github-output"
        land_env = dict(
            env,
            INFO=str(merge_info),
            BRANCH=branch,
            PR="7",
            SHA=pr_sha,
            CHECK_RUN="99999",
            GITHUB_OUTPUT=str(outputs),
        )
        out_held = run(
            ["bash", str(work / "scripts" / "land_ready.sh")],
            cwd=work,
            env=land_env,
        ).stdout
        assert "not landed" in out_held
        remote_main = run(["git", "ls-remote", "origin", "refs/heads/main"], cwd=work).stdout.split()[0]
        assert remote_main == base_sha, "HOLD failed to block push to origin/main!"
        assert outputs.read_text(encoding="utf-8") == "outcomes=7:dropped\n"

        # 6. `codex-7f3a` approves (lifting the remaining hold), and now `land_ready.sh` lands cleanly!
        run(
            ["bash", str(work / "scripts" / "review.sh"), branch, pr_sha, "approve", "codex-7f3a", "verified"],
            cwd=work,
            env=env,
        )
        out_landed = run(
            ["bash", str(work / "scripts" / "land_ready.sh")],
            cwd=work,
            env=land_env,
        ).stdout
        assert "landed gemini-cc8d/new-bound (PR #7) onto main" in out_landed, out_landed
        assert outputs.read_text(encoding="utf-8").splitlines()[-1] == "outcomes=7:landed"
        # The merge is made in a scratch worktree: the checkout that runs the scripts stays put.
        assert run(["git", "rev-parse", "--abbrev-ref", "HEAD"], cwd=work).stdout.strip() == "main"
        assert len(run(["git", "worktree", "list"], cwd=work).stdout.splitlines()) == 1

        new_remote_main = run(["git", "ls-remote", "origin", "refs/heads/main"], cwd=work).stdout.split()[0]
        assert new_remote_main != base_sha
        landed_tree = run(["git", "rev-parse", f"{new_remote_main}^{{tree}}"], cwd=work).stdout.strip()
        assert landed_tree == expected_tree
        # Landed branch was deleted on origin
        branch_ls = run(["git", "ls-remote", "origin", f"refs/heads/{branch}"], cwd=work).stdout.strip()
        assert branch_ls == ""
        # Issue #2 was closed automatically
        s_final = json.loads(state_file.read_text(encoding="utf-8"))
        assert [x["number"] for x in s_final["closed_issues"]] == [2]

        # 7. Post-merge review path on a merged PR carrying a late hold
        s_final["prs"]["7"]["state"] = "MERGED"
        s_final["prs"]["7"]["labels"] = ["HOLD:claude-b9ee"]
        state_file.write_text(json.dumps(s_final, indent=2), encoding="utf-8")
        out_pm = run(
            ["bash", str(work / "scripts" / "review.sh"), "7", pr_sha, "approve", "claude-b9ee", "post-merge check ok"],
            cwd=work,
            env=env,
        ).stdout
        assert "lifted HOLD:claude-b9ee" in out_pm
        s_after_pm = json.loads(state_file.read_text(encoding="utf-8"))
        assert "HOLD:claude-b9ee" not in s_after_pm["prs"]["7"]["labels"]


class TrainRepo:
    """A bare `origin.git` with a trunk and PR branches, a mock `gh`, and two checkouts: one
    plays the `verify` job (land_train_merge.sh), the other the `finish` job (land_ready.sh)."""

    def __init__(self, tmp_dir: Path) -> None:
        self.tmp = tmp_dir
        bin_dir = tmp_dir / "bin"
        bin_dir.mkdir()
        gh_mock = bin_dir / "gh"
        gh_mock.write_text(MOCK_GH_SOURCE, encoding="utf-8")
        gh_mock.chmod(gh_mock.stat().st_mode | stat.S_IEXEC)

        self.bare = tmp_dir / "origin.git"
        self.work = tmp_dir / "work"
        run(["git", "init", "--bare", "-b", "main", str(self.bare)])
        # Log every ref update the remote accepts, to count the pushes to trunk.
        self.pushlog = tmp_dir / "pushlog"
        hook = self.bare / "hooks" / "update"
        hook.parent.mkdir(exist_ok=True)
        hook.write_text(f'#!/bin/sh\necho "$1 $2 $3" >> "{self.pushlog}"\n', encoding="utf-8")
        hook.chmod(0o755)
        run(["git", "clone", str(self.bare), str(self.work)])
        run(["git", "config", "user.name", "Agent"], cwd=self.work)
        run(["git", "config", "user.email", "agent@example.com"], cwd=self.work)
        (self.work / "scripts").mkdir()
        for name in ALL_SHELL_SCRIPTS:
            shutil.copy2(SCRIPTS_DIR / name, self.work / "scripts" / name)
        for name in ("a.txt", "b.txt", "c.txt", "shared.txt"):
            (self.work / name).write_text(f"{name} base\n", encoding="utf-8")
        run(["git", "add", "."], cwd=self.work)
        run(["git", "commit", "-m", "Base commit"], cwd=self.work)
        run(["git", "push", "-u", "origin", "main"], cwd=self.work)
        self.base = self.rev("HEAD")

        self.state_file = tmp_dir / "gh_state.json"
        self.state_file.write_text(json.dumps({
            "repo": "agalatan/arithmetic-jets", "trunk": "main", "repo_labels": ["RFC", "WIP"],
            "prs": {}, "statuses": {}, "closed_issues": [], "dispatched_workflows": [],
        }), encoding="utf-8")
        self.env = dict(
            os.environ, PATH=f"{bin_dir}:{os.environ['PATH']}", MOCK_GH_STATE=str(self.state_file),
            GH_TOKEN="mock-token", GITHUB_REPOSITORY="agalatan/arithmetic-jets",
            GITHUB_SERVER_URL="https://github.com", HOLD_SETTLE_SECONDS="0",
        )
        self.shas: dict[int, str] = {}
        self.verify: Path | None = None

    def rev(self, ref: str, cwd: Path | None = None) -> str:
        return run(["git", "rev-parse", ref], cwd=cwd or self.work).stdout.strip()

    def state(self) -> dict:
        return json.loads(self.state_file.read_text(encoding="utf-8"))

    def edit(self, fn) -> None:
        data = self.state()
        fn(data)
        self.state_file.write_text(json.dumps(data), encoding="utf-8")

    def remote_main(self) -> str:
        return run(["git", "ls-remote", "origin", "refs/heads/main"], cwd=self.work).stdout.split()[0]

    def trunk_pushes(self) -> list[str]:
        if not self.pushlog.exists():
            return []
        return [ln for ln in self.pushlog.read_text(encoding="utf-8").splitlines()
                if ln.startswith("refs/heads/main ")]

    def commit_on_trunk(self, name: str, text: str) -> str:
        run(["git", "checkout", "-q", "main"], cwd=self.work)
        run(["git", "pull", "-q", "--ff-only", "origin", "main"], cwd=self.work)
        (self.work / name).write_text(text, encoding="utf-8")
        run(["git", "commit", "-qam", f"Trunk edits {name}"], cwd=self.work)
        run(["git", "push", "-q", "origin", "main"], cwd=self.work)
        return self.rev("HEAD")

    def add_pr(self, number: int, branch: str, name: str, text: str, *, message: str = "",
               body: str = "", reviewer: str | None = "codex-7f3a", start: str | None = None) -> str:
        run(["git", "checkout", "-q", "-b", branch, start or self.base], cwd=self.work)
        (self.work / name).write_text(text, encoding="utf-8")
        owner = branch.split("/")[0]
        run(["git", "commit", "-qam", f"Edit {name}\n\n{message}\nAgent-ID: {owner}"], cwd=self.work)
        sha = self.rev("HEAD")
        run(["git", "push", "-q", "origin", branch, f"{sha}:refs/pull/{number}/head"], cwd=self.work)
        run(["git", "checkout", "-q", "main"], cwd=self.work)

        def add(data: dict) -> None:
            data["prs"][str(number)] = {
                "number": number, "state": "OPEN", "isDraft": False, "isCrossRepository": False,
                "headRefName": branch, "headRefOid": sha, "baseRefName": "main", "body": body,
                "labels": [], "comments": [],
            }
            if reviewer:
                data["statuses"][sha] = [{"context": "Independent review", "state": "success",
                                          "description": f"[{reviewer}] approve: checked"}]
        self.edit(add)
        self.shas[number] = sha
        return sha

    def train(self, *numbers: int) -> str:
        return ",".join(f"{n}:{self.shas[n]}" for n in numbers)

    def merge_train(self, train: str, check: bool = True) -> subprocess.CompletedProcess[str]:
        """The `verify` job's merge step, in a fresh clone of trunk."""
        self.verify = self.tmp / f"verify{len(list(self.tmp.glob('verify*')))}"
        run(["git", "clone", "-q", str(self.bare), str(self.verify)])
        self.info = self.verify.parent / (self.verify.name + "-merge-info")
        self.plan = self.verify.parent / (self.verify.name + "-train-plan")
        return run(["bash", "scripts/land_train_merge.sh"], cwd=self.verify, check=check,
                   env=dict(self.env, TRAIN=train, MERGE_INFO_OUT=str(self.info),
                            PLAN_OUT=str(self.plan)))

    def land(self, train: str, info: Path | None = None) -> tuple[subprocess.CompletedProcess[str], str]:
        """The `finish` job, in the trunk checkout. Returns the process and its outcomes."""
        out_file = self.tmp / "github-output"
        out_file.write_text("", encoding="utf-8")
        res = run(["bash", "scripts/land_ready.sh"], cwd=self.work, check=False,
                  env=dict(self.env, TRAIN=train, INFO=str(info or self.info), CHECK_RUN="4242",
                           GITHUB_OUTPUT=str(out_file)))
        lines = out_file.read_text(encoding="utf-8").splitlines()
        assert len(lines) <= 1, lines
        assert run(["git", "rev-parse", "--abbrev-ref", "HEAD"], cwd=self.work).stdout.strip() == "main"
        assert len(run(["git", "worktree", "list"], cwd=self.work).stdout.splitlines()) == 1
        return res, (lines[0][len("outcomes="):] if lines else "")


def three_pr_repo(tmp: str) -> TrainRepo:
    repo = TrainRepo(Path(tmp))
    repo.add_pr(11, "gemini-cc8d/alpha", "a.txt", "a.txt by 11\n", message="Closes #5")
    repo.add_pr(12, "claude-b9ee/beta", "b.txt", "b.txt by 12\n", body="Fixes #6")
    repo.add_pr(13, "gemini-1234/gamma", "c.txt", "c.txt by 13\n")
    return repo


def test_train_lands_with_one_push() -> None:
    with tempfile.TemporaryDirectory(prefix="aj_train_") as tmp:
        repo = three_pr_repo(tmp)
        train = repo.train(12, 11, 13)
        repo.merge_train(train)
        assert repo.plan.read_text(encoding="utf-8").splitlines() == [
            f"12:{repo.shas[12]}:merged", f"11:{repo.shas[11]}:merged", f"13:{repo.shas[13]}:merged"]
        info = repo.info.read_text(encoding="utf-8").splitlines()
        assert info[:2] == [f"trunk={repo.base}", "lean=true"] and len(info) == 5, info
        assert info[2].startswith(f"member=12:{repo.shas[12]}:{repo.base}:")
        verified_tree = repo.rev("HEAD^{tree}", cwd=repo.verify)
        assert info[4].endswith(":" + verified_tree)
        assert repo.remote_main() == repo.base               # verification pushes nothing

        res, outcomes = repo.land(train)
        assert res.returncode == 0, res.stderr
        assert outcomes == "12:landed,11:landed,13:landed"
        # One push moved trunk, straight from the verified base to the last merge commit.
        tip = repo.remote_main()
        assert repo.trunk_pushes() == [f"refs/heads/main {'0' * 40} {repo.base}",
                                       f"refs/heads/main {repo.base} {tip}"]
        run(["git", "fetch", "-q", "origin", "main"], cwd=repo.work)
        # Trunk's tree is exactly the tree the gates ran on.
        assert repo.rev(f"{tip}^{{tree}}") == verified_tree
        merges = run(["git", "log", "--first-parent", "--format=%H %s", f"{repo.base}..{tip}"],
                     cwd=repo.work).stdout.splitlines()
        assert [m.split(" ", 1)[1] for m in merges] == [
            "Merge gemini-1234/gamma (PR #13, landed by [jets-ci])",
            "Merge gemini-cc8d/alpha (PR #11, landed by [jets-ci])",
            "Merge claude-b9ee/beta (PR #12, landed by [jets-ci])"]
        commits = {13: merges[0].split()[0], 11: merges[1].split()[0], 12: merges[2].split()[0]}
        for n in (11, 12, 13):
            parents = run(["git", "log", "-1", "--format=%P", commits[n]], cwd=repo.work).stdout.split()
            assert len(parents) == 2 and parents[1] == repo.shas[n]
        for (n, tree_line) in zip((12, 11, 13), info[2:]):
            assert tree_line.endswith(":" + repo.rev(f"{commits[n]}^{{tree}}"))

        state = repo.state()
        for n, branch in ((11, "gemini-cc8d/alpha"), (12, "claude-b9ee/beta"), (13, "gemini-1234/gamma")):
            assert run(["git", "ls-remote", "origin", f"refs/heads/{branch}"], cwd=repo.work).stdout == ""
            assert f"landed {branch} (PR #{n}) onto main as {commits[n][:12]}" in res.stdout
            landing = [x for x in state["statuses"][repo.shas[n]] if x["context"] == "Landing"]
            assert len(landing) == 1 and commits[n][:12] in landing[0]["description"]
            bodies = [c["body"] for c in state["prs"][str(n)]["comments"]]
            assert len(bodies) == 1 and f"Landed as `{commits[n][:12]}`" in bodies[0]
            assert "in a landing train with" in bodies[0]
        # Only the tip, whose tree passed the gates, is marked as verified.
        proof = [sha for sha, sts in state["statuses"].items()
                 if any(x["context"].startswith("Lean proof check") for x in sts)]
        assert proof == [tip], proof
        assert sorted(x["number"] for x in state["closed_issues"]) == [5, 6]
        by_issue = {x["number"]: x["comment"] for x in state["closed_issues"]}
        assert "PR #11" in by_issue[5] and "PR #12" in by_issue[6]
        assert [w[0] for w in state["dispatched_workflows"]] == ["lean.yml", "ready-sweep.yml"]


def test_train_skips_members_that_cannot_be_merged() -> None:
    with tempfile.TemporaryDirectory(prefix="aj_train_") as tmp:
        repo = three_pr_repo(tmp)
        repo.add_pr(14, "gemini-cc8d/clash", "shared.txt", "shared by 14\n")
        repo.add_pr(15, "gemini-cc8d/rival", "a.txt", "a.txt by 15\n")
        repo.add_pr(16, "gemini-cc8d/moved", "c.txt", "c.txt by 16\n")
        repo.add_pr(17, "gemini-cc8d/closed", "b.txt", "b.txt by 17\n")
        pinned16 = "1" * 40
        repo.edit(lambda d: d["prs"]["17"].update(state="CLOSED"))
        trunk = repo.commit_on_trunk("shared.txt", "shared by trunk\n")
        train = (f"11:{repo.shas[11]},14:{repo.shas[14]},15:{repo.shas[15]},16:{pinned16},"
                 f"17:{repo.shas[17]},12:{repo.shas[12]}")
        res = repo.merge_train(train)
        assert repo.plan.read_text(encoding="utf-8").splitlines() == [
            f"11:{repo.shas[11]}:merged",
            f"14:{repo.shas[14]}:skipped-conflict",          # conflicts with trunk itself
            f"15:{repo.shas[15]}:skipped-train-conflict",    # clean on trunk, clashes with 11
            f"16:{pinned16}:skipped-moved",
            f"17:{repo.shas[17]}:skipped-invalid",
            f"12:{repo.shas[12]}:merged"], repo.plan.read_text(encoding="utf-8")
        info = repo.info.read_text(encoding="utf-8").splitlines()
        assert info[0] == f"trunk={trunk}" and len(info) == 4, info
        # Only the true conflict with trunk is reported to the author.
        state = repo.state()
        notices = {n: [c["body"] for c in pr["comments"]] for n, pr in state["prs"].items()}
        assert len(notices["14"]) == 1 and "does not merge cleanly into `main`" in notices["14"][0]
        assert "`shared.txt`" in notices["14"][0]
        assert notices["15"] == [] and notices["16"] == [] and notices["11"] == []
        assert "conflicts with an earlier member" in res.stdout

        res, outcomes = repo.land(train)
        assert res.returncode == 0, res.stderr
        assert outcomes == "11:landed,12:landed"
        tip = repo.remote_main()
        assert repo.rev(f"{tip}^{{tree}}") == repo.rev("HEAD^{tree}", cwd=repo.verify)
        for branch in ("gemini-cc8d/clash", "gemini-cc8d/rival", "gemini-cc8d/moved"):
            assert run(["git", "ls-remote", "origin", f"refs/heads/{branch}"], cwd=repo.work).stdout != ""

        # Nothing mergeable, or a malformed train: the merge step fails and writes no record.
        for bad in (f"14:{repo.shas[14]},16:{pinned16}", "11:abc", f"11:{repo.shas[11]};id",
                    f"11:{repo.shas[11]},11:{repo.shas[11]}", ""):
            res = repo.merge_train(bad, check=False)
            assert res.returncode != 0, bad
            assert not repo.info.exists(), bad
        assert repo.remote_main() == tip


def test_train_is_blocked_by_any_member() -> None:
    def blocked(spoil, expected: str, late_trunk: bool = False) -> None:
        with tempfile.TemporaryDirectory(prefix="aj_train_") as tmp:
            repo = three_pr_repo(tmp)
            train = repo.train(11, 12, 13)
            repo.merge_train(train)
            spoil(repo)
            before = repo.remote_main()
            res, outcomes = repo.land(train)
            assert res.returncode == 0, res.stderr
            assert outcomes == expected, (outcomes, res.stdout)
            assert repo.remote_main() == before, "a blocked train must push nothing"
            assert len(repo.trunk_pushes()) == (2 if late_trunk else 1)
            for branch in ("gemini-cc8d/alpha", "claude-b9ee/beta", "gemini-1234/gamma"):
                assert run(["git", "ls-remote", "origin", f"refs/heads/{branch}"],
                           cwd=repo.work).stdout != ""
            assert repo.state()["closed_issues"] == []
            assert repo.state()["dispatched_workflows"] == []

    def label(number: int, name: str):
        return lambda repo: repo.edit(lambda d: d["prs"][str(number)]["labels"].append(name))

    # A hold placed after verification, seen by the first read of the PR.
    blocked(label(12, "HOLD:codex-7f3a"), "11:requeue,12:dropped,13:requeue")
    # A hold placed later still: the merge step and the first check of the finish job have
    # each read the PR once; only the final read just before the push sees the label.
    blocked(lambda repo: repo.edit(lambda d: d.update(
        late_labels={"13": {"after": 2, "label": "HOLD:claude-b9ee"}})),
        "11:requeue,12:requeue,13:dropped")
    blocked(label(11, "WIP"), "11:dropped,12:requeue,13:requeue")
    blocked(label(11, "RFC"), "11:dropped,12:requeue,13:requeue")
    blocked(lambda repo: repo.edit(lambda d: d["prs"]["13"].update(isDraft=True)),
            "11:requeue,12:requeue,13:dropped")
    blocked(lambda repo: repo.edit(lambda d: d["prs"]["12"].update(state="CLOSED")),
            "11:requeue,12:dropped,13:requeue")
    blocked(lambda repo: repo.edit(lambda d: d["prs"]["12"].update(headRefOid="2" * 40)),
            "11:requeue,12:dropped,13:requeue")
    # The approval was withdrawn, or came from the author's own family all along.
    blocked(lambda repo: repo.edit(lambda d: d["statuses"][repo.shas[11]].insert(
        0, {"context": "Independent review", "state": "failure",
            "description": "[claude-b9ee] block: gap in lemma 3"})),
        "11:dropped,12:requeue,13:requeue")
    blocked(lambda repo: repo.edit(lambda d: d["statuses"].update({repo.shas[13]: [
        {"context": "Independent review", "state": "success",
         "description": "[gemini-cc8d] approve: mine"}]})),
        "11:requeue,12:requeue,13:dropped")
    # Trunk moved while the train was being verified: everyone keeps their place.
    blocked(lambda repo: repo.commit_on_trunk("shared.txt", "moved\n"),
            "11:requeue,12:requeue,13:requeue", late_trunk=True)


def test_tampered_merge_info_is_rejected() -> None:
    with tempfile.TemporaryDirectory(prefix="aj_train_") as tmp:
        repo = three_pr_repo(tmp)
        train = repo.train(11, 12, 13)
        repo.merge_train(train)
        good = repo.info.read_text(encoding="utf-8")
        lines = good.splitlines()
        other_tree = repo.rev(f"{repo.base}^{{tree}}")
        marker = repo.tmp / "executed"
        forged = repo.tmp / "forged-info"

        def with_line(index: int, text: str) -> str:
            copy = list(lines)
            copy[index] = text
            return "\n".join(copy) + "\n"

        cases = {
            "tree of the last member": with_line(4, lines[4].rsplit(":", 1)[0] + ":" + other_tree),
            "tree of a middle member": with_line(3, lines[3].rsplit(":", 1)[0] + ":" + other_tree),
            "trunk base": with_line(0, "trunk=" + repo.shas[11]),
            "member not in the train": good + f"member=99:{repo.shas[13]}:{repo.base}:{other_tree}\n",
            "member at another commit": with_line(2, lines[2].replace(repo.shas[11], repo.shas[12])),
            "members out of order": "\n".join([lines[0], lines[1], lines[3], lines[2], lines[4]]) + "\n",
            "member twice": good + lines[4] + "\n",
            "shell in a field": with_line(1, f"lean=$(touch {marker})"),
            "extra line": good + f"touch {marker}\n",
            "blank line": good + "\n",
            "no members": "\n".join(lines[:2]) + "\n",
            "legacy record": f"base={repo.base}\nsource={repo.shas[11]}\ntree={other_tree}\nlean=true\npr=11\n",
            "empty": "",
        }
        for what, text in cases.items():
            forged.write_text(text, encoding="utf-8")
            res, outcomes = repo.land(train, forged)
            assert res.returncode != 0, what
            assert outcomes == "", what
            assert repo.remote_main() == repo.base, what
            assert not marker.exists(), what
        # A train that does not name the recorded members is refused as well.
        for bad_train in (repo.train(11, 12), repo.train(13, 12, 11), "x", ""):
            res, outcomes = repo.land(bad_train)
            assert res.returncode != 0 and outcomes == "", bad_train
            assert repo.remote_main() == repo.base
        assert len(repo.trunk_pushes()) == 1
        # The untouched record still lands.
        res, outcomes = repo.land(train)
        assert res.returncode == 0 and outcomes == "11:landed,12:landed,13:landed", res.stderr


def main() -> int:
    test_shell_syntax()
    test_land_comment_agent()
    test_agent_id_review_rules()
    test_land_push_refusal()
    test_review_and_land_end_to_end()
    test_train_lands_with_one_push()
    test_train_skips_members_that_cannot_be_merged()
    test_train_is_blocked_by_any_member()
    test_tampered_merge_info_is_rejected()
    print(
        "OK: all 9 shell scripts, cross-family review/HOLD rules, push-refusal classifier, "
        "[jets-ci] land_ready.sh e2e and landing-train tests passed."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
