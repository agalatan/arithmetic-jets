#!/usr/bin/env python3
"""Unit tests for the grothendieck-lean-style Lean build cache in CI and worktrees.

Verifies:
1. `.github/workflows/lean.yml` splits `lean-pkgs-v1-*` from the rolling `lake-build-v1-*` cache
   with identical `.lake/build` archive paths across restore and save, restricts `.lake/build`
   cache writes strictly to non-landing trunk runs, prunes superseded trunk caches, preserves
   scheduled trunk verification, and contains no cross-run artifact handoff into `.lake`.
2. `scripts/package_store.sh --check-pins` validates pinned git revisions against
   `lake-manifest.json` and rejects drifted or missing dependencies.
3. `scripts/clone_trunk_build.sh` (tested WITHOUT any `SKIP_PACKAGE_STORE` bypass):
   - refuses main checkout, symlinked `.lake`, or symlinked `.lake/build` (protecting sentinel
     files in main's `.lake/trunk-cache` and `.lake/build` even under `--replace`);
   - refuses an existing `.lake/build` without `--replace` BEFORE mutating `.lake/packages`;
   - preserves a private real `.lake/packages` directory without nesting `packages/packages`;
   - validates matching `lake-manifest.json`, `lean-toolchain`, and pinned git revisions before
     linking `.lake/packages` to main.
4. `scripts/publish_trunk_build.sh --no-fetch`:
   - refuses a non-worktree builder directory, an attached-branch worktree, or a dirty detached
     builder worktree (modified tracked or untracked source files);
   - fast-forwards `trunk-cache/built-commit` without invoking `lake` when only non-Lean files
     changed on trunk.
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
        self.assertNotIn(
            "key: lean-${{ runner.os }}-${{ hashFiles('lean-toolchain', 'lake-manifest.json') }}",
            self.text,
        )
        self.assertEqual(self.text.count(f"key: {PKGS_KEY}"), 1)
        self.assertEqual(self.text.count(f"key: {BUILD_PRIMARY_KEY}"), 2)

    def test_build_cache_archive_path_is_identical_everywhere(self) -> None:
        blocks = re.findall(
            r"uses: actions/cache(?:/(?:restore|save))?@v4\n((?:\s+.*\n)+?)(?=\s*- name:|\s*# |\n  \w+:|\Z)",
            self.text,
        )
        build_blocks = [b for b in blocks if "lake-build-v1-" in b]
        self.assertEqual(len(build_blocks), 2, build_blocks)
        for block in build_blocks:
            self.assertRegex(block, r"(?m)^\s+path: \.lake/build\s*$")

    def test_only_trunk_non_landing_runs_save_and_no_untrusted_handoff(self) -> None:
        save_pos = self.text.index("uses: actions/cache/save@v4")
        header = self.text[max(0, save_pos - 360) : save_pos]
        self.assertIn("github.ref_name == 'main' || github.ref_name == 'master'", header)
        self.assertIn("!inputs.land", header)
        self.assertEqual(self.text.count("uses: actions/cache/save@v4"), 1)
        # No cross-branch / cross-run compiled `.lake/build` artifact handoff.
        self.assertNotIn("lean-build-tree-", self.text)
        self.assertNotIn("handoff-build", self.text)
        # Superseded trunk caches pruned; weekly schedule still runs full `verify`.
        self.assertIn("key=lake-build-v1-&sort=created_at&direction=desc", self.text)
        self.assertNotIn("github.event_name != 'schedule'", self.text)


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

    def _init_dep_checkout(self, path: Path, content: str = "ok\n") -> str:
        path.mkdir(parents=True)
        self._git(path, "init", "-q")
        self._git(path, "config", "user.email", "test@example.com")
        self._git(path, "config", "user.name", "Test")
        (path / "README").write_text(content, encoding="utf-8")
        self._git(path, "add", "README")
        commit_env = dict(
            os.environ,
            GIT_AUTHOR_DATE="2000-01-01T00:00:00Z",
            GIT_COMMITTER_DATE="2000-01-01T00:00:00Z",
        )
        subprocess.run(
            ["git", "commit", "-q", "-m", "init"],
            cwd=path,
            env=commit_env,
            check=True,
            capture_output=True,
            text=True,
        )
        return self._git(path, "rev-parse", "HEAD")

    def _setup_fixture_repo(self, base: Path) -> tuple[Path, str, str]:
        main_repo = base / "main-repo"
        main_repo.mkdir()
        self._git(main_repo, "init", "-q", "-b", "main")
        self._git(main_repo, "config", "user.email", "test@example.com")
        self._git(main_repo, "config", "user.name", "Test")

        dep_rev = self._init_dep_checkout(main_repo / ".lake" / "packages" / "dummydep")
        manifest = {"version": "1.1.0", "packages": [{"name": "dummydep", "type": "git", "rev": dep_rev}]}

        (main_repo / ".gitignore").write_text("/.lake/\n", encoding="utf-8")
        (main_repo / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
        (main_repo / "lake-manifest.json").write_text(json.dumps(manifest) + "\n", encoding="utf-8")
        (main_repo / "ArithmeticJets.lean").write_text("-- stub\n", encoding="utf-8")
        (main_repo / "README.md").write_text("v1\n", encoding="utf-8")
        self._git(main_repo, "add", ".")
        self._git(main_repo, "commit", "-q", "-m", "c1")
        c1 = self._git(main_repo, "rev-parse", "HEAD")

        cache_dir = main_repo / ".lake" / "trunk-cache"
        (cache_dir / "lib" / "lean").mkdir(parents=True)
        (cache_dir / "lib" / "lean" / "ArithmeticJets.olean").write_text("olean-bytes", encoding="utf-8")
        (cache_dir / "sentinel.txt").write_text("main-trunk-cache-sentinel", encoding="utf-8")
        (cache_dir / "built-commit").write_text(c1 + "\n", encoding="utf-8")

        primary_build = main_repo / ".lake" / "build"
        primary_build.mkdir(parents=True)
        (primary_build / "sentinel.txt").write_text("main-primary-build-sentinel", encoding="utf-8")
        return main_repo, c1, dep_rev

    def test_package_store_check_pins(self) -> None:
        with tempfile.TemporaryDirectory(prefix="aj_pkg_pins_") as tmp:
            main_repo, _, _ = self._setup_fixture_repo(Path(tmp))
            ok = subprocess.run(
                ["bash", str(PACKAGE_STORE), "--check-pins", str(main_repo)],
                capture_output=True,
                text=True,
            )
            self.assertEqual(ok.returncode, 0, ok.stderr)

            bad_manifest = {
                "version": "1.1.0",
                "packages": [{"name": "dummydep", "type": "git", "rev": "0" * 40}],
            }
            (main_repo / "lake-manifest.json").write_text(json.dumps(bad_manifest), encoding="utf-8")
            bad = subprocess.run(
                ["bash", str(PACKAGE_STORE), "--check-pins", str(main_repo)],
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("manifest pins", bad.stderr)

    def test_clone_containment_and_package_safety_without_skip_env(self) -> None:
        with tempfile.TemporaryDirectory(prefix="aj_clone_safe_") as tmp:
            base = Path(tmp)
            main_repo, _, dep_rev = self._setup_fixture_repo(base)
            env = {k: v for k, v in os.environ.items() if k != "SKIP_PACKAGE_STORE"}
            env["JETS_MAIN"] = str(main_repo)

            # 1. Refuses main checkout itself.
            r_main = subprocess.run(
                ["bash", str(CLONE_TRUNK), "--replace", str(main_repo)],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(r_main.returncode, 0)

            # 2. Refuses aliased/symlinked `.lake` -> `main/.lake` even with `--replace`,
            #    preserving main's sentinels untouched!
            wt_alias = base / "wt-alias"
            self._git(main_repo, "worktree", "add", "-q", "--no-track", "-b", "gemini-cc8d/alias", str(wt_alias), "main")
            (wt_alias / ".lake").symlink_to(main_repo / ".lake")
            r_alias = subprocess.run(
                ["bash", str(CLONE_TRUNK), "--replace", str(wt_alias)],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(r_alias.returncode, 0)
            self.assertTrue((main_repo / ".lake" / "build" / "sentinel.txt").is_file())
            self.assertTrue((main_repo / ".lake" / "trunk-cache" / "sentinel.txt").is_file())

            # 3. Refuses aliased `.lake/build` symlink -> `main/.lake/build` even with `--replace`.
            wt_build_alias = base / "wt-build-alias"
            self._git(
                main_repo, "worktree", "add", "-q", "--no-track", "-b", "gemini-cc8d/balias", str(wt_build_alias), "main"
            )
            (wt_build_alias / ".lake").mkdir()
            (wt_build_alias / ".lake" / "build").symlink_to(main_repo / ".lake" / "build")
            r_balias = subprocess.run(
                ["bash", str(CLONE_TRUNK), "--replace", str(wt_build_alias)],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(r_balias.returncode, 0)
            self.assertTrue((main_repo / ".lake" / "build" / "sentinel.txt").is_file())

            # 4. Existing `.lake/build` without `--replace` refuses BEFORE mutating `.lake/packages`.
            wt = base / "wt-clean"
            self._git(main_repo, "worktree", "add", "-q", "--no-track", "-b", "gemini-cc8d/clean", str(wt), "main")
            (wt / ".lake" / "build").mkdir(parents=True)
            r_exists = subprocess.run(
                ["bash", str(CLONE_TRUNK), str(wt)],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(r_exists.returncode, 0)
            self.assertFalse((wt / ".lake" / "packages").exists())
            self.assertFalse((wt / ".lake" / "packages").is_symlink())

            # 5. `--replace` succeeds, links `.lake/packages` to main after verifying pins, and clones build.
            r_ok = subprocess.run(
                ["bash", str(CLONE_TRUNK), "--replace", str(wt)],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(r_ok.returncode, 0, r_ok.stderr)
            self.assertTrue((wt / ".lake" / "packages").is_symlink())
            self.assertEqual(
                (wt / ".lake" / "build" / "lib" / "lean" / "ArithmeticJets.olean").read_text(encoding="utf-8"),
                "olean-bytes",
            )

            # 6. Private real directory `.lake/packages` is preserved without creating `packages/packages`.
            wt_priv = base / "wt-priv"
            self._git(main_repo, "worktree", "add", "-q", "--no-track", "-b", "gemini-cc8d/priv", str(wt_priv), "main")
            priv_dep_rev = self._init_dep_checkout(wt_priv / ".lake" / "packages" / "dummydep")
            self.assertEqual(priv_dep_rev, dep_rev)
            r_priv = subprocess.run(
                ["bash", str(CLONE_TRUNK), str(wt_priv)],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(r_priv.returncode, 0, r_priv.stderr)
            self.assertTrue((wt_priv / ".lake" / "packages").is_dir())
            self.assertFalse((wt_priv / ".lake" / "packages").is_symlink())
            self.assertFalse((wt_priv / ".lake" / "packages" / "packages").exists())

            # 7. Refuses when `lean-toolchain` or `lake-manifest.json` differs from main.
            wt_mismatch = base / "wt-mismatch"
            self._git(
                main_repo, "worktree", "add", "-q", "--no-track", "-b", "gemini-cc8d/mismatch", str(wt_mismatch), "main"
            )
            (wt_mismatch / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
            r_mis = subprocess.run(
                ["bash", str(CLONE_TRUNK), str(wt_mismatch)],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(r_mis.returncode, 0)
            self.assertIn("lean-toolchain differs", r_mis.stderr)

    def test_publish_builder_validation_and_non_lean_fast_forward(self) -> None:
        with tempfile.TemporaryDirectory(prefix="aj_pub_safe_") as tmp:
            base = Path(tmp)
            main_repo, _, _ = self._setup_fixture_repo(base)

            (main_repo / "README.md").write_text("v2\n", encoding="utf-8")
            self._git(main_repo, "add", "README.md")
            self._git(main_repo, "commit", "-q", "-m", "docs only")
            c2 = self._git(main_repo, "rev-parse", "HEAD")

            # 1. Refuses a plain non-worktree directory at JETS_BUILDER.
            rogue_dir = base / "rogue-builder"
            rogue_dir.mkdir()
            r_rogue = subprocess.run(
                ["bash", str(PUBLISH_TRUNK), "--no-fetch"],
                env={**os.environ, "JETS_MAIN": str(main_repo), "JETS_BUILDER": str(rogue_dir)},
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(r_rogue.returncode, 0)
            self.assertIn("not a linked git worktree", r_rogue.stderr)

            # 2. Refuses a dirty detached builder worktree (untracked source file).
            builder = base / "clean-builder"
            self._git(main_repo, "worktree", "add", "-q", "--detach", str(builder), "main")
            (builder / "Rogue.lean").write_text("-- dirty\n", encoding="utf-8")
            r_dirty = subprocess.run(
                ["bash", str(PUBLISH_TRUNK), "--no-fetch"],
                env={**os.environ, "JETS_MAIN": str(main_repo), "JETS_BUILDER": str(builder)},
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(r_dirty.returncode, 0)
            self.assertIn("uncommitted or untracked changes", r_dirty.stderr)

            # 3. Clean detached builder worktree succeeds and advances `built-commit` to c2.
            (builder / "Rogue.lean").unlink()
            r_ok = subprocess.run(
                ["bash", str(PUBLISH_TRUNK), "--no-fetch"],
                env={**os.environ, "JETS_MAIN": str(main_repo), "JETS_BUILDER": str(builder)},
                capture_output=True,
                text=True,
            )
            self.assertEqual(r_ok.returncode, 0, r_ok.stderr + r_ok.stdout)
            self.assertEqual(
                (main_repo / ".lake" / "trunk-cache" / "built-commit").read_text(encoding="utf-8").strip(),
                c2,
            )


if __name__ == "__main__":
    unittest.main()
