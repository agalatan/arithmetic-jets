#!/usr/bin/env bash
# Report a PR branch that conflicts with the current trunk (`main` or `master`).
# Called by `.github/workflows/lean.yml` (on landing merge conflict) and `scripts/ready_sweep.sh`.
# Comments at most once per `(branch, short-tip)` on the open PR and any referenced issues.
# Usage: scripts/ready_conflict_notice.sh <branch> <conflicting-file>...

set -u

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=scripts/agent_ids.sh
source "${SCRIPT_DIR}/agent_ids.sh"

branch="$1"
shift
files=("$@")

trunk="$(detect_trunk_branch .)"
tip="$(git rev-parse --short "origin/${branch}")"
trunk_sha="$(git rev-parse --short "origin/${trunk}")"
log="$(git log --reverse --format=%B "origin/${trunk}..origin/${branch}" 2>/dev/null || true)"
owners="$(printf '%s\n' "$log" | sed -nE 's/.*Agent-ID: *([A-Za-z0-9_-]+).*/\1/p')"
if [[ "$branch" =~ ^(${agent_id_re})/ ]]; then
  owners="${BASH_REMATCH[1]}"$'\n'"${owners}"
elif [[ "$branch" =~ ^(${agent_kind_re})/ ]]; then
  owners="${BASH_REMATCH[1]}"$'\n'"${owners}"
fi
owners="$(printf '%s\n' "$owners" | awk 'NF && !seen[$0]++' | paste -sd ' ' -)"
issues="$(printf '%s\n' "$log" | grep -oiE '(refs|close[sd]?|fix(e[sd])?|resolve[sd]?) +#[0-9]+' \
  | grep -oE '[0-9]+' | sort -un)"
marker="<!-- ready-conflict:${branch}:${tip} -->"
list="$(printf -- '- `%s`\n' "${files[@]}")"

body="[jets-ci] \`${branch}\` (\`${tip}\`) does not merge cleanly into \`${trunk}\` (\`${trunk_sha}\`). Conflicting files:
${list}
Owner(s): ${owners:-unknown}. Run \`AGENT_ID=<your-id> scripts/sync_master.sh\`, merge \`origin/${trunk}\` into \`${branch}\`, resolve every conflict by understanding both sides, re-run the verification checks, and push \`${branch}\` (AGENTS.md §3).
${marker}"

echo "::error::${branch} conflicts with ${trunk}: ${files[*]} (owners: ${owners:-unknown})"
[[ -n "${GITHUB_STEP_SUMMARY:-}" ]] && printf '%s\n' "$body" >> "$GITHUB_STEP_SUMMARY"

pr="$(gh pr list --head "$branch" --state open --json number --jq '.[0].number // empty' 2>/dev/null || true)"
for n in $(printf '%s\n%s\n' "$pr" "$issues" | awk 'NF && !seen[$0]++'); do
  if [[ "${DRY_RUN:-0}" == "1" ]]; then
    echo "--- would comment on #${n}:"
    printf '%s\n' "$body"
    continue
  fi
  gh issue view "$n" --json comments -q '.comments[].body' 2>/dev/null | grep -qF "$marker" && continue
  gh issue comment "$n" --body "$body" >/dev/null || true
done

exit 0
