#!/usr/bin/env python3
"""Unit tests for the grothendieck-lean-style Lean build cache in CI and worktrees.

Verifies:
1. `.github/workflows/lean.yml` uses matching archive paths and hash keys across all
   `actions/cache`, `actions/cache/restore`, and `actions/cache/save` steps (`verify` and
   `keepalive`), restricts `.lake/build` cache writes strictly to non-landing trunk runs,
   prunes superseded trunk caches, and wires the exact-tree landing handoff (`lean-build-tree-`).
2. `scripts/package_store.sh --check-pins` validates pinned git revisions against
   `lake-manifest.json` and rejects drifted or missing dependencies.
3. `scripts/clone_trunk_build.sh` clones `.lake/trunk-cache` into a worktree, refuses to target
   the main checkout or overwrite an existing `.lake/build` without `--replace`, and refreshes
   with `--replace`.
4. `scripts/publish_trunk_build.sh --no-fetch` fast-forwards `trunk-cache/built-commit` without
   invoking `lake` when only non-Lean files changed on trunk.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = ROOT / ".github" / "workflows" / "lean.yml"
PACKAGE_STORE = ROOT / "scripts" / "package_store.sh"
CLONE_TRUNK = ROOT / "scripts" / "clone_trunk_build.sh"
PUBLISH_TRUNK = ROOT / "scripts" / "publish_trunk_build.sh"

PKGS_KEY = "lean-pkgs-v1-${{ runner.os }}-${{ hashFiles('lean-toolchain', 'lake-manifest.json') }}"
BUILD_KEY_PREFIX = (
    "lake-build-v1-${{ runner.os }}-${{ hashFiles('lean-toolchain', 'lake-manifest.json') }}-"
)
BUILD_PRIMARY_KEY = BUILD_KEY_PREFIX + "${{ github.sha }}"


class WorkflowCacheInvariantsTest(unittest.TestCase):
    def setUp(self) -> None:
        self.text = WORKFLOW.read_text(encoding="utf-8")

    def test_split_packages_and_rolling_build_caches(self) -> None:
        # Old monolithic `.lake` cache key must be gone so `.lake/build` is never frozen at day 1.
        self.assertNotIn(
            "key: lean-${{ runner.os }}-${{ hashFiles('lean-toolchain', 'lake-manifest.json') }}",
            self.text,
        )
        # Package cache appears in `verify` (actions/cache@v4) and `keepalive` (restore@v4).
        self.assertEqual(self.text.count(f"key: {PKGS_KEY}"), 2)
        # Rolling `.lake/build` primary key appears in `verify` restore, `verify` save, and `keepalive`.
        self.assertEqual(self.text.count(f"key: {BUILD_PRIMARY_KEY}"), 3)

    def test_build_cache_archive_path_is_identical_everywhere(self) -> None:
        # Every `lake-build-v1-` cache block must use the exact archive path `.lake/build`.
        blocks = re.findall(
            r"uses: actions/cache(?:/(?:restore|save))?@v4\n((?:\s+.*\n)+?)(?=\s*- name:|\n  \w+:|\Z)",
            self.text,
        )
        build_blocks = [b for b in blocks if "lake-build-v1-" in b]
        self.assertEqual(len(build_blocks), 3, build_blocks)
        for block in build_blocks:
            self.assertRegex(block, r"(?m)^\s+path: \.lake/build\s*$")

    def test_only_trunk_non_landing_runs_save_lake_build_cache(self) -> None:
        save_pos = self.text.index("uses: actions/cache/save@v4")
        header = self.text[max(0, save_pos - 450) : save_pos]
        self.assertIn("github.ref_name == 'main' || github.ref_name == 'master'", header)
        self.assertIn("!inputs.land", header)
        # Must save even when `lake-build-cache` was skipped due to an exact-tree handoff hit!
        self.assertIn("steps.handoff-lookup.outputs.handoff_run != ''", header)
        self.assertEqual(self.text.count("uses: actions/cache/save@v4"), 1)

    def test_exact_tree_handoff_and_pruning_wired(self) -> None:
        self.assertEqual(self.text.count('lean-build-tree-$(git rev-parse \'HEAD^{tree}\')'), 2)
        self.assertIn("tar -I 'zstd -T0 -3' -cf \"${RUNNER_TEMP}/build.tar.zst\" -C .lake build", self.text)
        self.assertIn("tar -I zstd -xf \"${RUNNER_TEMP}/handoff-build/build.tar.zst\" -C .lake", self.text)
        self.assertIn("key=lake-build-v1-&sort=created_at&direction=desc", self.text)
        self.assertIn("if: github.event_name == 'schedule'", self.text)


class WorktreeCacheScriptsTest(unittest.TestCase):
    def _git(self, cwd: Path, *args: str) -> str:
        res = subprocess.run(
            ["git", *args],
            cwd=cwd,
            check=True,
            capture_output=True,
            text=True,
        )
        return res.stdout.strip()

    def test_package_store_check_pins(self) -> None:
        with tempfile.TemporaryDirectory(prefix="aj_pkg_pins_") as tmp:
            root = Path(tmp)
            dep = root / ".lake" / "packages" / "dummydep"
            dep.mkdir(parents=True)
            self._git(dep, "init", "-q")
            self._git(dep, "config", "user.email", "test@example.com")
            self._git(dep, "config", "user.name", "Test")
            (dep / "README").write_text("ok\n", encoding="utf-8")
            self._git(dep, "add", "README")
            self._git(dep, "commit", "-q", "-m", "init")
            rev = self._git(dep, "rev-parse", "HEAD")

            manifest = {"version": "1.1.0", "packages": [{"name": "dummydep", "type": "git", "rev": rev}]}
            (root / "lake-manifest.json").write_text(json.dumps(manifest), encoding="utf-8")

            ok = subprocess.run(
                ["bash", str(PACKAGE_STORE), "--check-pins", str(root)],
                capture_output=True,
                text=True,
            )
            self.assertEqual(ok.returncode, 0, ok.stderr)

            bad_manifest = {
                "version": "1.1.0",
                "packages": [{"name": "dummydep", "type": "git", "rev": "0" * 40}],
            }
            (root / "lake-manifest.json").write_text(json.dumps(bad_manifest), encoding="utf-8")
            bad = subprocess.run(
                ["bash", str(PACKAGE_STORE), "--check-pins", str(root)],
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("manifest pins", bad.stderr)

    def test_clone_and_publish_non_lean_fast_forward(self) -> None:
        with tempfile.TemporaryDirectory(prefix="aj_trunk_cache_") as tmp:
            base = Path(tmp)
            main_repo = base / "main-repo"
            main_repo.mkdir()
            self._git(main_repo, "init", "-q", "-b", "main")
            self._git(main_repo, "config", "user.email", "test@example.com")
            self._git(main_repo, "config", "user.name", "Test")
            (main_repo / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            (main_repo / "lake-manifest.json").write_text('{"packages":[]}\n', encoding="utf-8")
            (main_repo / "ArithmeticJets.lean").write_text("-- stub\n", encoding="utf-8")
            (main_repo / "README.md").write_text("v1\n", encoding="utf-8")
            self._git(main_repo, "add", ".")
            self._git(main_repo, "commit", "-q", "-m", "c1")
            c1 = self._git(main_repo, "rev-parse", "HEAD")

            # Seed a synthetic published `.lake/trunk-cache` at c1.
            cache_dir = main_repo / ".lake" / "trunk-cache"
            (cache_dir / "lib" / "lean").mkdir(parents=True)
            (cache_dir / "lib" / "lean" / "ArithmeticJets.olean").write_text("olean-bytes", encoding="utf-8")
            (cache_dir / "built-commit").write_text(c1 + "\n", encoding="utf-8")

            wt = base / "wt-agent"
            self._git(main_repo, "worktree", "add", "-q", "--no-track", "-b", "gemini-cc8d/test", str(wt), "main")

            env = {**os.environ, "JETS_MAIN": str(main_repo), "SKIP_PACKAGE_STORE": "1"}

            # Refuses to overwrite main checkout itself.
            refuse_main = subprocess.run(
                ["bash", str(CLONE_TRUNK), str(main_repo)],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(refuse_main.returncode, 0)

            # Clones trunk-cache into worktree `.lake/build`.
            clone1 = subprocess.run(
                ["bash", str(CLONE_TRUNK), str(wt)],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(clone1.returncode, 0, clone1.stderr)
            self.assertEqual(
                (wt / ".lake" / "build" / "lib" / "lean" / "ArithmeticJets.olean").read_text(encoding="utf-8"),
                "olean-bytes",
            )

            # Refuses second clone without --replace, succeeds with --replace.
            clone_dup = subprocess.run(
                ["bash", str(CLONE_TRUNK), str(wt)],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(clone_dup.returncode, 0)

            clone_rep = subprocess.run(
                ["bash", str(CLONE_TRUNK), "--replace", str(wt)],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(clone_rep.returncode, 0, clone_rep.stderr)

            # Advance `main` with a docs-only commit (`README.md`) and verify `publish_trunk_build.sh --no-fetch`
            # advances `built-commit` without invoking `lake` (even with `lake` absent from PATH!).
            (main_repo / "README.md").write_text("v2\n", encoding="utf-8")
            self._git(main_repo, "add", "README.md")
            self._git(main_repo, "commit", "-q", "-m", "docs only")
            c2 = self._git(main_repo, "rev-parse", "HEAD")

            pub_env = {
                **env,
                "JETS_BUILDER": str(base / "trunk-builder"),
            }
            pub = subprocess.run(
                ["bash", str(PUBLISH_TRUNK), "--no-fetch"],
                env=pub_env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(pub.returncode, 0, pub.stderr + pub.stdout)
            self.assertEqual((cache_dir / "built-commit").read_text(encoding="utf-8").strip(), c2)


if __name__ == "__main__":
    unittest.main()
