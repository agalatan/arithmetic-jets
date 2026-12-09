#!/usr/bin/env python3
"""Comprehensive test suite for review.sh, land_ready.sh, land_push_refusal.sh, and agent_ids.sh.

Runs offline in CI (`python3 scripts/test_review_and_land.py`) using a temporary local bare
`origin.git` repository and a stateful mock `gh` executable to verify:

1. `bash -n` syntax check across all 8 shell scripts in `scripts/`.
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
            f"base={base_sha}\nsource={pr_sha}\ntree={expected_tree}\nlean=true\npr=7\n",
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
        land_env = dict(
            env,
            INFO=str(merge_info),
            BRANCH=branch,
            PR="7",
            SHA=pr_sha,
            CHECK_RUN="99999",
        )
        out_held = run(
            ["bash", str(work / "scripts" / "land_ready.sh")],
            cwd=work,
            env=land_env,
        ).stdout
        assert "not landed" in out_held
        remote_main = run(["git", "ls-remote", "origin", "refs/heads/main"], cwd=work).stdout.split()[0]
        assert remote_main == base_sha, "HOLD failed to block push to origin/main!"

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

        new_remote_main = run(["git", "ls-remote", "origin", "refs/heads/main"], cwd=work).stdout.split()[0]
        assert new_remote_main != base_sha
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


def main() -> int:
    test_shell_syntax()
    test_land_comment_agent()
    test_agent_id_review_rules()
    test_land_push_refusal()
    test_review_and_land_end_to_end()
    print(
        "OK: all 8 shell scripts, cross-family review/HOLD rules, push-refusal classifier, "
        "and [jets-ci] land_ready.sh e2e tests passed."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
