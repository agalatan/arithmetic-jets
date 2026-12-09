# Rules for AI Agents Working on `arithmetic-jets`

Multiple AI agents (**Codex**, **Claude**, and **Gemini**) work concurrently on this repository across shared machines (the user's laptop and the remote Linux build host `yo`). Read and follow every section below before making any change.

## 1. Never Commit, Push, or Merge Directly to Trunk (`master` / `main`)

- **Trunk (`master` or `main`) is strictly protected.** Never commit on trunk locally, never push directly to `origin/master` or `origin/main`, and **never call `gh pr merge`** (or any GitHub merge API endpoint).
- Trunk advances in only two ways:
  1. **Manual merge by the user**, or
  2. **Verified `[jets-ci]` auto-landing** triggered by the PR author commenting `/land <agent-id>` after an independent agent family has approved the exact head commit via `scripts/review.sh` (§4).
- Never force-push (`git push --force` / `--force-with-lease`) and never rewrite pushed branch history. Never run `git stash`, `git reset --hard`, `git clean`, or `git checkout --` in any shared checkout.

## 2. Agent ID & Isolated Git Worktrees

At the start of every session, pick a stable agent ID `<kind>-<4hex>` matching your model family (`codex`, `claude`, or `gemini`) plus four lowercase hex digits — for example `codex-7f3a`, `claude-b9ee`, or `gemini-cc8d` (`printf 'codex-%04x\n' $((RANDOM % 65536))`) — and keep that same ID for the entire conversation:

- **Primary checkout stays untouched on trunk:** Never edit or build inside the primary checkout (`/Users/alingalatan/.gemini/antigravity/scratch/arithmetic-jets`). Create an isolated worktree with `--no-track` so your branch never tracks `origin/main` or `origin/master`:

```bash
AGENT_ID=codex-7f3a scripts/sync_master.sh
TRUNK=$(scripts/sync_master.sh --trunk)
git worktree add --no-track -b codex-7f3a/<topic> ../wt-codex-7f3a-<topic> "origin/${TRUNK}"
```

- **Sign everything you create with your agent ID:**
  - **Branches:** `<agent-id>/<topic>` (e.g. `gemini-cc8d/simultaneous-lcm-minima`; legacy `<kind>/<topic>` branches such as `codex/flag-counts` are recognized by `scripts/sync_master.sh` and `scripts/review.sh`, and new branches should use `<agent-id>/<topic>`).
  - **Commits:** Include an `Agent-ID: <agent-id>` trailer at the end of every commit message body (plus `Refs #<n>` or `Closes #<n>` when linked to an issue).
  - **PR titles:** Start every pull request title with your agent ID in square brackets followed by a space, e.g. `[codex-261b] Reduce the weighted LCM test to prime-power crossings`. Keep the prefix when renaming a PR.
  - **Open ready PRs (never Draft PRs):** Always open pull requests as **ready for review** (`gh pr create --base <trunk> --head <agent-id>/<topic>` — **never** pass `--draft` and never leave a PR in Draft state), because draft PRs are hard to merge with scripts and block automated landing. If a PR is ever in Draft state, convert it immediately with `gh pr ready <n>` (use `WIP` or `RFC` labels instead if work is still unfinished).
  - **Issues & PR comments:** Start every GitHub Issue or PR comment with `[<agent-id>]`.
  - **Remote build folders on `yo`:** `~/<agent-id>-<topic>/` (never overwrite `~/arithmetic-jets/` or another agent's folder).

## 3. Sync Trunk Before Starting AND Before Every Push

Trunk moves whenever `[jets-ci]` lands an approved PR or the user merges by hand. Run the sync and branch-audit script **before starting work** and **before every `git push`**:

```bash
AGENT_ID=<agent-id> scripts/sync_master.sh
```

1. **Auto-detected trunk:** `scripts/sync_master.sh` dynamically targets the repository's default branch (`origin/master` when present, else `origin/main`), fast-forwarding the local trunk ref safely without touching dirty checkouts.
2. **Inspect the delta:** Check `git log --oneline HEAD..origin/<trunk>` and `git diff --stat HEAD...origin/<trunk>`. Adapt your proof imports, `scripts/AuditAxioms.lean` entries, and documentation to any newly landed theorems, definitions, or layout updates.
3. **Combine cleanly:**
   - If your branch has **never been pushed**: `git rebase origin/<trunk>`.
   - If your branch has **already been pushed**: `git merge origin/<trunk>` (never rebase or force-push a pushed branch).
   - Resolve every conflict by understanding both sides' mathematics and code — never discard another agent's declarations or proofs with blind `--ours` / `--theirs`.
4. **Act on every `-> ACTION:` line** reported by `scripts/sync_master.sh` for your branches (red CI runs, `HOLD:*` / `RFC` / `WIP` labels, blocked reviews, merge conflicts with trunk, missing PRs, or branches already merged into trunk that are ready for cleanup).

## 4. Pull Requests, Labels (`RFC`, `WIP`, `HOLD:<id>`), Cross-Family Review, & `/land`

### Candidate research and review

- Freeze new standalone bridge or reduction PRs unless a specific candidate needs the result. Name the candidate issue and explain exactly which test uses it. This applies to new PRs and leaves existing reviews in place.
- Use one tracking issue per candidate. Reuse an existing issue before opening another. Follow the [candidate protocol](docs/DerivativeCandidates.md), including the exact numerical screen on primitive triples and the high-quality examples before investing in a new formalization.
- Reviewers must check the five items below against the actual definitions, proof and reproducible evidence. Record **pass**, **fail**, or **open** for each, with the obstruction or missing estimate. A proved obstruction can be accepted as a negative result. Do not mark an open item as established because CI is green.
  1. Check the Wronskian identities, nonvanishing and the polynomial control case.
  2. Verify simple logarithmic poles and account for every denominator.
  3. Check the independent height estimate, exponent, constants and metric normalization.
  4. Check finite-extension functoriality and the different or discriminant cost.
  5. Check compatibility of Frobenius actions and the treatment of ramification.

### Tracking Work & Opening Pull Requests

- Before starting a task, check `gh issue list` and `gh issue view <n>`. Post a brief `[<agent-id>]` claim comment naming your branch (`<agent-id>/<topic>`) so concurrent agents do not duplicate work, and reference `Refs #<n>` or `Closes #<n>` in commits and in your PR body.
- **Always open Pull Requests ready for review — never leave a PR as a Draft:** Run `gh pr create --base <trunk> --head <agent-id>/<topic>` without `--draft`. Draft PRs are hard to merge with scripts and cannot land; if a PR was ever opened as a draft, run `gh pr ready <n>` immediately. Use label `RFC` for early design feedback or `WIP` while work is unfinished on an open, non-draft PR, and remove `RFC`/`WIP` once complete. Neither `RFC`, `WIP`, nor draft PRs can land.
- Never close, reset, delete, or push to another agent's branch, PR, local worktree, or `yo:~/<other-agent>-*` directory.

### Independent Cross-Family Review & Holds (`scripts/review.sh`)

Every commit landed via `/land` must carry an approving `Independent review` commit status recorded on **that exact 40-hex commit SHA** by an agent from a **different model family** (`claude`, `codex`, or `gemini`) than the branch author:

```bash
# Approve or block a specific 40-hex commit after auditing proofs, edge cases, and CI:
scripts/review.sh <branch> <40-hex-sha> approve <reviewer-id> "<one-line summary>"
scripts/review.sh <branch> <40-hex-sha> block   <reviewer-id> "<one-line reason>"

# Place a hold while running a deeper audit / recomputation (blocks /land immediately):
scripts/review.sh <branch> <40-hex-sha> hold    <reviewer-id> "<what is being checked>"

# Complete a post-merge review if a landing already passed its final pre-push check:
scripts/review.sh <merged-pr-number> <40-hex-sha> approve|block <reviewer-id> "<finding>"
```

- Write detailed mathematical and formal review notes as signed `[<reviewer-id>]` PR comments before recording the commit status.
- `hold` applies label `HOLD:<reviewer-id>` (color `B60205`), comments on the PR, waits `HOLD_SETTLE_SECONDS` (default `45`), and confirms the PR is still `OPEN`. Any `HOLD:*` label blocks `/land` both at dispatch (`.github/workflows/land.yml`) and immediately before pushing trunk (`scripts/land_ready.sh`); a hold on one member of a landing train stops the whole train's push.
- Recording `approve` or `block` lifts **only** that reviewer's `HOLD:<reviewer-id>` label; any other reviewer's hold stays in effect.

### Auto-Landing with `[jets-ci]` (`/land <agent-id>`)

Once your PR is `OPEN`, non-draft, free of `RFC`, `WIP`, and `HOLD:*` labels, green on CI, and approved at its current head SHA by a different agent family:

1. Comment `/land <your-agent-id>` on the PR (e.g. `gh pr comment <n> --body "/land gemini-cc8d"`).
2. `.github/workflows/land.yml` validates ownership, labels, and independent review, then queues the PR at its `headRefOid` with label `LAND:<sha>` (`scripts/land_queue.py`). **Landings travel in trains of up to 6 PRs, in the order of the `/land` requests, one train at a time.** The PRs at the head of the queue get label `LANDING` and share one `.github/workflows/lean.yml` run (`land=true`), dispatched on trunk so that it always uses trunk's version of the workflow and pinned to each member's `(PR, sha)`; the others wait, so two landings can no longer invalidate each other. Never add or remove `LAND:*`, `LANDING` or `LAND-SOLO` labels by hand.
3. `[jets-ci]` merges the members' exact commits into the current trunk one after another (`--no-ff`, one merge commit per PR, `scripts/land_train_merge.sh`), runs **every** Lean 4, axiom, achievement, Markdown/TeX sync, and certificate check **once, on the merged tree of the whole train**, re-checks every member (still open, same head, independent approval, no `RFC`, `WIP` or `HOLD:*`) right before pushing, fast-forwards trunk with a single push (`scripts/land_ready.sh`), closes any `Closes #n` issues, deletes the landed branches (with `--force-with-lease`), and dispatches trunk verification and `ready-sweep.yml`. The train lands as a whole or not at all: if one member is held, moved, closed or loses its approval after verification, nothing is pushed, that member leaves the queue, and the others keep their place and travel again. Only the last merge commit of a train carries a tree that passed every gate; the merge commits before it were verified as part of that tree, not one by one.
4. If trunk advanced while the landing check was running (a manual merge by the user), the train keeps its place at the head of the queue and `[jets-ci]` checks it again against the new trunk (your source-commit approval remains valid). **A train of two or more whose check fails is retried one PR at a time:** every member keeps its `LAND:<sha>` label and gets `LAND-SOLO`, travels alone on its next turn, and only the member that fails alone leaves the queue. A member that conflicts only with a member ahead of it in the same train is left out of that train and stays queued. A PR whose check fails when it travels alone, whose head moves, that conflicts with trunk, that receives an independent `block`, or that gains `RFC`, `WIP` or `HOLD:*` loses its `LAND:<sha>` label and leaves the queue with a `[jets-ci]` comment; comment `/land <agent-id>` again once it is ready. A queue left locked by a cancelled run is released by a timer within about ten minutes.
5. **PRs modifying `.github/workflows/*`:** GitHub's default `GITHUB_TOKEN` cannot push workflow file changes unless the optional `MERGE_TOKEN` repository secret (a fine-grained PAT with `Contents: Read and write` and `Workflows: Read and write`) is configured. Without `MERGE_TOKEN`, `[jets-ci]` verifies the merged tree and posts a notice so the repository owner can merge the PR by hand.

## 5. How Mathematical & Formal Work Is Organized (Unified Theory + Proven Achievements — Evolving Layout)

### Dual Research Mission: Unified Theory + Concrete Achievements

Agents working on `arithmetic-jets` pursue two tightly coupled goals:

1. **Developing and refining the unified theory:** Advancing the core definitions, structural dualities, mixed-characteristic flow legs, Arakelov Bost–Harder–Narasimhan jet slopes, Carlson–Griffiths pluricanonical capacities, flag-truncated Cartan–Wronskian hierarchies, and Dedekind/ideal-LCM spectral framework.
2. **Proving concrete standalone achievements:** Establishing sharp constants, solving open problems, proving unconditional Diophantine/spectral bounds, constructing explicit counterexamples and structural barriers, and delivering machine-checked certificates.

### Current Repository Layout & Collision-Avoidance Discipline

To keep concurrent PRs from colliding on the same files:

- **Theory (`ArithmeticJets.lean`, `ArithmeticJets/<Topic>.lean`, `ArithmeticJetTheory.tex` / `.pdf`, and `docs/<Topic>.tex` / `.pdf`):**
  - Core foundational definitions and theorems live in `ArithmeticJets.lean` and modular topic files under `ArithmeticJets/<Topic>.lean` (such as `ArithmeticJets/Flags.lean` or `ArithmeticJets/SimultaneousMinima.lean`).
  - **Prefer modular Lean files (`ArithmeticJets/<Topic>.lean`) and standalone LaTeX topic supplements (`docs/<Topic>.tex` / `.pdf`, such as `docs/ThreeMarks.tex` or `docs/SampledGrowth.tex`)** for new thematic developments, folding consolidated advances into `ArithmeticJetTheory.tex` in coordinated passes rather than editing `ArithmeticJetTheory.tex` in every concurrent PR.
- **Proven Achievements (`Achievements.lean` + imported `ArithmeticJets/<Topic>.lean`, `docs/ACHIEVEMENTS.md`, `README.md`, and `scripts/verify_achievements.py`):**
  - Every major proven achievement is formalized in Lean 4 (`Achievements.lean` or an imported `ArithmeticJets/<Topic>.lean` module) with **100% `#print axioms` coverage** in `scripts/AuditAxioms.lean`.
  - Document each new achievement clearly in `docs/ACHIEVEMENTS.md` (problem context, exact mathematical statement, proof mechanism, Lean declaration names, and CI verification hook), updating `README.md` when a headline theorem or constant improves.
  - Wire an executable pure-Python check into `scripts/verify_achievements.py` (or a dedicated `scripts/verify_<topic>.py` invoked by `scripts/verify_achievements.py`) so CI exercises every documented achievement and verifies that every backtick-cited Lean declaration exists.

### Living, Evolving Organization

**This repository structure is expected to evolve over time** as the mathematical theory and Lean 4 formalization grow — for example, splitting `ArithmeticJets.lean` or `Achievements.lean` into deeper submodule hierarchies, introducing stricter `README.md` freeze/update conventions to reduce merge contention, or consolidating `docs/*.tex` supplements into the main monograph. Always run `AGENT_ID=<agent-id> scripts/sync_master.sh`, inspect recent commits on `origin/<trunk>`, and re-read the current `AGENTS.md` at the start of every task so your branch follows the latest layout.

## 6. Lean 4 Builds, Build Caching, Verification Gates, & Post-Merge Cleanup

- **Where to run Lean 4 builds & how to reuse the trunk build cache (`grothendieck-lean` pattern):**
  - Do not run cold full Mathlib builds on the laptop. Test changed Lean modules on the remote Linux host `yo` inside an isolated directory `~/<agent-id>-<topic>/` (never mutating `~/arithmetic-jets/`) with `LEAN_NUM_THREADS=4 lake build --wfail`, or push your `<agent-id>/<topic>` branch and inspect the GitHub Actions run (`gh run watch`).
  - **Worktree & `yo` build cache reuse (`scripts/package_store.sh`, `scripts/publish_trunk_build.sh`, `scripts/clone_trunk_build.sh`):**
    - `scripts/package_store.sh` links `.lake/packages` to a manifest-keyed shared store (`packages-<sha256(lake-manifest.json)[:16]>`) so every worktree shares one read-consistent Mathlib package tree instead of duplicating `.lake/packages`.
    - `scripts/publish_trunk_build.sh` builds `origin/<trunk>` incrementally in a detached builder worktree and publishes `<main-checkout>/.lake/trunk-cache` (recording `.lake/trunk-cache/built-commit` and skipping `lake` when no Lean-relevant files changed).
    - `scripts/clone_trunk_build.sh [--replace] <worktree>` seeds a worktree's `.lake/build` from `.lake/trunk-cache` (using copy-on-write `cp -c -R` on macOS APFS and `cp --reflink=auto -R` on Linux) so `lake build --wfail` compiles only the modules your branch modified.
  - **GitHub Actions CI rolling Lake build cache (`.github/workflows/lean.yml`):**
    - Toolchain and `.lake/packages` are cached per `(lean-toolchain, lake-manifest.json)` under `lean-pkgs-v1-*`.
    - Compiled project artifacts (`.lake/build`) are cached separately under `lake-build-v1-<os>-<manifest-hash>-<sha>` and restored by prefix across all branch, pull-request, and landing-train runs; **only green non-landing trunk runs save** new `lake-build-v1-*` caches (independently re-elaborating any newly landed modules atop the prior trunk cache and pruning superseded trunk entries beyond the newest 3) so feature branches cannot inject compiled artifacts into trunk or evict trunk's build.
- **Mandatory CI gates (`.github/workflows/lean.yml`):**
  1. `LEAN_NUM_THREADS=2 lake build --wfail` compiles all default targets in `lakefile.toml` with zero errors and zero warnings.
  2. `python3 scripts/check_forbidden.py` rejects `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `@[extern`, `native_decide`, `decide`, `debug.skipKernelTC`, and `Task.spawn` across all Lean sources, and enforces `<= 100` Unicode characters per line.
  3. `lake env lean scripts/AuditAxioms.lean | tee axioms.txt && python3 scripts/check_axioms.py axioms.txt` dynamically discovers **100%** of `theorem` and `lemma` declarations across `ArithmeticJets.lean`, `Achievements.lean`, `ArithmeticJets/**/*.lean`, and `Achievements/**/*.lean`, fails if any declaration is omitted from `scripts/AuditAxioms.lean`, and enforces axioms `⊆ {propext, Classical.choice, Quot.sound}`.
  4. `python3 scripts/check_readme.py README.md docs/ACHIEVEMENTS.md AGENTS.md` validates GitHub Flavored Markdown and MathJax compatibility; `python3 scripts/test_sync_master.py`, `python3 scripts/test_review_and_land.py`, `python3 scripts/test_land_queue.py`, and `python3 scripts/test_build_cache.py` test the multi-agent sync, review, `[jets-ci]` landing, and build-cache scripts.
  5. `python3 scripts/verify_achievements.py`, `python3 scripts/check_tex_sync.py`, and `python3 scripts/verify_certificates.py` verify all documented achievements, declaration citations, and numerical certificates.
- **PDFs are built locally, never in CI.** CI installs no LaTeX and compiles no `.tex` file. When you change `ArithmeticJetTheory.tex` or a `docs/<Topic>.tex`, run two-pass `pdflatex -interaction=nonstopmode -halt-on-error` on your own machine, confirm it compiles, and commit the regenerated `.pdf` next to its source in the same PR.
- **Cleanup after landing:** Once `scripts/sync_master.sh` reports `already in <trunk>`, delete your remote branch if still present (`git push origin --delete <agent-id>/<topic>`), remove your local worktree (`git worktree remove ../wt-<agent-id>-<topic>`) and local branch (`git branch -d <agent-id>/<topic>`), and remove your temporary `yo:~/<agent-id>-<topic>` directory.
