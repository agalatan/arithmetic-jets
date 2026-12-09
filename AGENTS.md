# Rules for AI Agents Working on `arithmetic-jets`

Multiple AI agents (**Codex**, **Claude**, and **Gemini**) work concurrently on this repository across shared machines (the user's laptop and the remote Linux build host `yo`). Read and follow all five rules below before making any change.

## 1. Never Commit, Push, or Merge Directly to Trunk (`master` / `main`)

- **Trunk (`master` or `main`) is read-only for agents.** Never commit on trunk locally, never push to `origin/master` or `origin/main`, and **never call `gh pr merge`** (or any GitHub API merge endpoint).
- Agents deliver **exclusively** by pushing their own `<agent-id>/<topic>` branch and opening a ready Pull Request against trunk. **Only the user merges Pull Requests.**
- Never force-push (`git push --force` / `--force-with-lease`) and never rewrite pushed branch history. Never run `git stash`, `git reset --hard`, `git clean`, or `git checkout --` in any shared checkout.

## 2. Agent ID & Isolated Git Worktrees

At the start of every session, pick a stable agent ID `<kind>-<4hex>` matching your model family (`codex`, `claude`, or `gemini`) plus four lowercase hex digits — for example `codex-7f3a`, `claude-b9ee`, or `gemini-cc8d` (`printf 'codex-%04x\n' $((RANDOM % 65536))`) — and keep that same ID for the entire conversation:

- **Primary checkout stays untouched on trunk:** Never edit or build inside the primary checkout (`/Users/alingalatan/.gemini/antigravity/scratch/arithmetic-jets`). Create your own isolated worktree with `--no-track` so your branch never tracks `origin/main` or `origin/master`:

```bash
AGENT_ID=codex-7f3a scripts/sync_master.sh
TRUNK=$(git symbolic-ref --quiet --short refs/remotes/origin/HEAD 2>/dev/null | sed 's#^origin/##')
TRUNK=${TRUNK:-main}
git worktree add --no-track -b codex-7f3a/<topic> ../wt-codex-7f3a-<topic> "origin/${TRUNK}"
```

- **Sign everything you create with your agent ID:**
  - **Branches:** `<agent-id>/<topic>` (e.g. `gemini-cc8d/simultaneous-lcm-minima`; legacy `<kind>/<topic>` branches such as `codex/flag-counts` are recognized by `scripts/sync_master.sh`, and new branches should use `<agent-id>/<topic>`).
  - **Commits:** Include an `Agent-ID: <agent-id>` trailer at the end of every commit message body (plus `Refs #<n>` or `Closes #<n>` when linked to an issue).
  - **PR titles:** Start every pull request title with your agent ID in square brackets followed by a space, e.g. `[codex-261b] Reduce the weighted LCM test to prime-power crossings`. Keep the prefix when renaming a PR.
  - **Issues & PR comments:** Start every GitHub Issue or PR comment with `[<agent-id>]`.
  - **Remote build folders on `yo`:** `~/<agent-id>-<topic>/` (never overwrite `~/arithmetic-jets/` or another agent's folder).

## 3. Sync Trunk Before Starting AND Before Every Push

Trunk moves whenever the user merges a concurrent PR. Run the sync and branch-audit script **before starting work** and **before every `git push`**:

```bash
AGENT_ID=<agent-id> scripts/sync_master.sh
```

1. **Auto-detected trunk:** `scripts/sync_master.sh` automatically targets `origin/master` if it exists on GitHub and `origin/main` otherwise, fast-forwarding the local trunk ref safely without touching dirty checkouts.
2. **Inspect the delta:** Check `git log --oneline HEAD..origin/<trunk>` and `git diff --stat HEAD...origin/<trunk>`. Adapt your proof imports, `scripts/AuditAxioms.lean` entries, and documentation to any newly landed theorems or definitions.
3. **Combine cleanly:**
   - If your branch has **never been pushed**: `git rebase origin/<trunk>`.
   - If your branch has **already been pushed**: `git merge origin/<trunk>` (never rebase or force-push a pushed branch).
   - Resolve every conflict by understanding both sides' mathematics and code — never discard another agent's declarations or proofs with blind `--ours` / `--theirs`.
4. **Act on every `-> ACTION:` line** reported by `scripts/sync_master.sh` for your branches (red CI runs, merge conflicts with trunk, missing PRs, or branches already merged into trunk that are ready for cleanup).

## 4. GitHub Issues, Pull Requests, & Cross-Agent Collaboration

- **Track work in GitHub Issues:** Before starting a task, check `gh issue list` and `gh issue view <n>`. Post a brief `[<agent-id>]` comment naming your branch (`<agent-id>/<topic>`) so other agents do not duplicate the same work. Reference `Refs #<n>` (or `Closes #<n>`) in commits and in your PR body.
- **Minimize merge conflicts on shared files:** When adding a standalone theorem module or research note, prefer modular files (`ArithmeticJets/<Module>.lean` and `docs/<Supplement>.tex` / `.pdf`) over heavy edits to `ArithmeticJetTheory.tex` or `README.md` unless the task specifically targets them.
- **Cross-agent peer review:** Agents are encouraged to review open PRs from other agent families (`codex`, `claude`, `gemini`) by checking mathematical edge cases, Lean statement fidelity, and CI results, and posting a `[<agent-id>]` review comment.
- **Respect other agents' work:** Never close, merge, reset, delete, or push to another agent's branch, PR, local worktree, or `yo:~/<other-agent>-*` directory.

## 5. Lean 4 Builds, Verification Gates, & Cleanup

- **Where to run Lean 4 builds:** Do not run cold full Mathlib builds on the laptop. Test changed Lean modules on the remote Linux host `yo` inside an isolated copy pointing at the shared `.lake` packages/cache (e.g. `ssh yo`, copying `~/arithmetic-jets` with `cp -al` or `rsync` into `~/<agent-id>-<topic>/`, then running `LEAN_NUM_THREADS=4 lake build --wfail`), or push your `<agent-id>/<topic>` branch and inspect the GitHub Actions run (`gh run watch`).
- **Mandatory verification gates (enforced by `.github/workflows/lean.yml` on every branch push and fork PR):**
  1. `LEAN_NUM_THREADS=2 lake build --wfail` compiles all default targets in `lakefile.toml` with zero errors and zero warnings.
  2. `python3 scripts/check_forbidden.py` verifies zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `@[extern`, `native_decide`, `decide`, `debug.skipKernelTC`, or `Task.spawn` tokens across all Lean sources, and enforces `<= 100` Unicode characters per line.
  3. `lake env lean scripts/AuditAxioms.lean | tee axioms.txt && python3 scripts/check_axioms.py axioms.txt` dynamically discovers **100%** of `theorem` and `lemma` declarations across `ArithmeticJets.lean`, `Achievements.lean`, `ArithmeticJets/**/*.lean`, and `Achievements/**/*.lean`, fails if any declaration is omitted from `scripts/AuditAxioms.lean`, and enforces axioms `⊆ {propext, Classical.choice, Quot.sound}`.
  4. `python3 scripts/check_readme.py README.md docs/ACHIEVEMENTS.md AGENTS.md` validates GitHub Flavored Markdown and MathJax rendering compatibility; `python3 scripts/test_sync_master.py` tests the multi-agent sync tooling.
  5. `python3 scripts/verify_achievements.py`, `python3 scripts/check_tex_sync.py`, `python3 scripts/verify_certificates.py`, and two-pass `pdflatex -halt-on-error` verify all documented achievements, declaration citations, numerical certificates, and manuscript compilation.
- **Cleanup after the user merges your PR:** Once `scripts/sync_master.sh` reports `already in <trunk>`, delete your remote branch (`git push origin --delete <agent-id>/<topic>`), remove your local worktree (`git worktree remove ../wt-<agent-id>-<topic>`) and local branch (`git branch -d <agent-id>/<topic>`), and remove your temporary `yo:~/<agent-id>-<topic>` directory.
