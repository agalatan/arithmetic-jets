#!/usr/bin/env python3
"""Unit & integration test suite for scripts/agent_ids.sh and scripts/sync_master.sh.

1. Validates shell syntax via `bash -n scripts/agent_ids.sh scripts/sync_master.sh`.
2. Creates an isolated temporary bare `origin.git` repository, a primary checkout, and
   linked worktrees to verify:
   - Trunk auto-detection on `main` and safe fast-forwarding of local `main`.
   - Owner parsing across `<kind>-<4hex>/<topic>` (`gemini-cc8d/test-feat`),
     `<kind>/<topic>` (`codex/flag-counts`), and `Agent-ID:` commit trailers.
   - `AGENT_ID=...` filtering and `-> ACTION:` guidance (open PR, never merge into trunk).
   - `git merge-tree --write-tree` conflict detection when trunk and a branch collide.
   - Merged-branch cleanup detection (`already in main`).
   - Automatic trunk switch to `master` as soon as `refs/heads/master` exists on `origin`.
"""

from __future__ import annotations

import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
AGENT_IDS_SH = ROOT / "scripts" / "agent_ids.sh"
SYNC_MASTER_SH = ROOT / "scripts" / "sync_master.sh"


def run(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        text=True,
        capture_output=True,
        check=True,
    )


def test_bash_syntax() -> None:
    run(["bash", "-n", str(AGENT_IDS_SH), str(SYNC_MASTER_SH)])


def test_sync_and_audit_fixture() -> None:
    with tempfile.TemporaryDirectory(prefix="aj_sync_test_") as tmp:
        tmp_dir = Path(tmp)
        bare = tmp_dir / "origin.git"
        seed = tmp_dir / "seed"
        primary = tmp_dir / "primary"
        wt_gem = tmp_dir / "wt-gemini"

        run(["git", "init", "--bare", "-b", "main", str(bare)])
        run(["git", "clone", str(bare), str(seed)])
        for repo in (seed,):
            run(["git", "config", "user.name", "Test Agent"], cwd=repo)
            run(["git", "config", "user.email", "test@example.com"], cwd=repo)

        # Seed initial trunk commit with scripts/
        (seed / "scripts").mkdir()
        shutil.copy2(AGENT_IDS_SH, seed / "scripts" / "agent_ids.sh")
        shutil.copy2(SYNC_MASTER_SH, seed / "scripts" / "sync_master.sh")
        (seed / "shared.txt").write_text("line 1\n", encoding="utf-8")
        run(["git", "add", "."], cwd=seed)
        run(["git", "commit", "-m", "Initial trunk commit"], cwd=seed)
        run(["git", "push", "-u", "origin", "main"], cwd=seed)

        # Clone primary checkout and configure user
        run(["git", "clone", str(bare), str(primary)])
        run(["git", "config", "user.name", "Primary User"], cwd=primary)
        run(["git", "config", "user.email", "user@example.com"], cwd=primary)

        # Push 1) a codex/<topic> branch and 2) a trailer-owned branch from `seed`
        run(["git", "checkout", "-b", "codex/flag-counts", "origin/main"], cwd=seed)
        (seed / "codex_note.txt").write_text("codex work\n", encoding="utf-8")
        run(["git", "add", "codex_note.txt"], cwd=seed)
        run(["git", "commit", "-m", "Add flag counts"], cwd=seed)
        run(["git", "push", "origin", "codex/flag-counts"], cwd=seed)

        run(["git", "checkout", "-b", "feature/trailer-owned", "origin/main"], cwd=seed)
        (seed / "claude_note.txt").write_text("claude work\n", encoding="utf-8")
        run(["git", "add", "claude_note.txt"], cwd=seed)
        run(
            ["git", "commit", "-m", "Add trailer branch\n\nAgent-ID: claude-b9ee"],
            cwd=seed,
        )
        run(["git", "push", "origin", "feature/trailer-owned"], cwd=seed)

        # Create a linked worktree from `primary` for `gemini-cc8d/conflict-branch`
        run(
            [
                "git",
                "worktree",
                "add",
                "--no-track",
                "-b",
                "gemini-cc8d/conflict-branch",
                str(wt_gem),
                "origin/main",
            ],
            cwd=primary,
        )
        (wt_gem / "shared.txt").write_text("gemini edit\n", encoding="utf-8")
        run(["git", "add", "shared.txt"], cwd=wt_gem)
        run(
            ["git", "commit", "-m", "Gemini branch edit\n\nAgent-ID: gemini-cc8d"],
            cwd=wt_gem,
        )
        run(["git", "push", "origin", "gemini-cc8d/conflict-branch"], cwd=wt_gem)

        # Advance origin/main from `seed` with a conflicting edit to shared.txt
        run(["git", "checkout", "main"], cwd=seed)
        (seed / "shared.txt").write_text("upstream main edit\n", encoding="utf-8")
        run(["git", "add", "shared.txt"], cwd=seed)
        new_main_commit = None
        run(["git", "commit", "-m", "Advance main on shared.txt"], cwd=seed)
        run(["git", "push", "origin", "main"], cwd=seed)
        new_main_commit = run(["git", "rev-parse", "--short", "HEAD"], cwd=seed).stdout.strip()

        # Also push a branch already merged into origin/main
        run(["git", " push", "origin", "main:refs/heads/gemini-cc8d/already-merged"] if False else ["git", "push", "origin", "main:refs/heads/gemini-cc8d/already-merged"], cwd=seed)

        base_env = dict(os.environ)
        base_env["SYNC_SKIP_GH"] = "1"

        # Run sync_master.sh from inside the linked worktree `wt_gem`!
        env_gem = dict(base_env, AGENT_ID="gemini-cc8d")
        out_gem = run(
            ["bash", str(wt_gem / "scripts" / "sync_master.sh")],
            cwd=wt_gem,
            env=env_gem,
        ).stdout

        assert f"main = {new_main_commit}" in out_gem, out_gem
        assert "gemini-cc8d/conflict-branch [gemini-cc8d]" in out_gem, out_gem
        assert "CONFLICT with main in: shared.txt" in out_gem, out_gem
        assert "gemini-cc8d/already-merged [gemini-cc8d]: already in main" in out_gem, out_gem
        assert "codex/flag-counts" not in out_gem, out_gem
        assert "feature/trailer-owned" not in out_gem, out_gem

        # Verify primary checkout's `main` was genuinely fast-forwarded
        prim_head = run(["git", "rev-parse", "--short", "HEAD"], cwd=primary).stdout.strip()
        assert prim_head == new_main_commit

        # Run unfiltered audit to verify codex/flag-counts and trailer-owned parsing
        env_all = dict(base_env)
        env_all.pop("AGENT_ID", None)
        out_all = run(
            ["bash", str(primary / "scripts" / "sync_master.sh")],
            cwd=primary,
            env=env_all,
        ).stdout
        assert "codex/flag-counts [codex]" in out_all, out_all
        assert "feature/trailer-owned [claude-b9ee]" in out_all, out_all
        assert "NEVER push or merge directly into main" in out_all, out_all

        # Reproduce an approved branch while its merged-tree CI run is in progress.
        gh = tmp_dir / "gh"
        gh.write_text(
            """#!/bin/sh
case "$1" in
    run) printf 'feature/trailer-owned\\t%s\\t%s\\t%s\\t123\\n' "$RUN_SHA" "$RUN_STATUS" "$RESULT" ;;
    pr) printf 'feature/trailer-owned\\t7\\tfalse\\t-\\t%s\\n' "$PR_SHA" ;;
    api) printf 'success\\t[gemini-cc8d] approve: checked proof\\n' ;;
esac
""",
            encoding="utf-8",
        )
        gh.chmod(0o755)
        tip = run(["git", "rev-parse", "origin/feature/trailer-owned"], cwd=primary).stdout.strip()

        def approved_audit(
            status: str, result: str, run_sha: str = tip, pr_sha: str = tip
        ) -> str:
            env = dict(
                base_env, AGENT_ID="claude-b9ee", SYNC_SKIP_GH="0",
                PATH=f"{tmp_dir}{os.pathsep}{base_env['PATH']}",
                PR_SHA=pr_sha, RUN_SHA=run_sha, RUN_STATUS=status, RESULT=result,
            )
            return run(["bash", "scripts/sync_master.sh"], cwd=primary, env=env).stdout

        pending = approved_audit("in_progress", "-")
        assert "approved by gemini-cc8d" in pending and "awaits CI" in pending, pending
        assert "awaits Independent review" not in pending and "/land" not in pending, pending
        for result in ("success", "failure"):
            stale = approved_audit("completed", result, run_sha=new_main_commit)
            assert "awaits CI" in stale and "/land" not in stale, stale
        moved = approved_audit("completed", "success", pr_sha=new_main_commit)
        assert "head changed" in moved and "/land" not in moved, moved
        failed = approved_audit("completed", "failure")
        assert "inspect failed check" in failed and "/land" not in failed, failed
        green = approved_audit("completed", "success")
        assert "GREEN and approved by gemini-cc8d" in green and "/land" in green, green

        # Push `master` to origin and verify automatic switch of trunk detection to `master`
        run(["git", "push", "origin", "main:refs/heads/master"], cwd=seed)
        out_master = run(
            ["bash", str(wt_gem / "scripts" / "sync_master.sh")],
            cwd=wt_gem,
            env=env_gem,
        ).stdout
        assert f"master = {new_main_commit}" in out_master, out_master


def main() -> int:
    test_bash_syntax()
    test_sync_and_audit_fixture()
    print("OK: scripts/agent_ids.sh and scripts/sync_master.sh passed all syntax and git-worktree fixture tests.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
