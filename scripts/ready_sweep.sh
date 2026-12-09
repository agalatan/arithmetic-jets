#!/usr/bin/env bash
# Sweep all open same-repository Pull Requests after trunk advances and notify any PR whose
# branch conflicts with the new trunk (`main` or `master`). Deduplicated per branch tip commit.

set -u

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=scripts/agent_ids.sh
source "${SCRIPT_DIR}/agent_ids.sh"

cd "$(git -C "${SCRIPT_DIR}/.." rev-parse --show-toplevel)" || exit 1
trunk="$(detect_trunk_branch .)"
git fetch -q --prune origin "$trunk"

found=0
for branch in $(gh pr list --state open --limit 200 --json headRefName,isCrossRepository \
                  --jq '.[] | select(.isCrossRepository | not) | .headRefName'); do
  git fetch -q origin "+refs/heads/${branch}:refs/remotes/origin/${branch}" || continue
  ref="origin/${branch}"
  git merge-base --is-ancestor "$ref" "origin/${trunk}" && continue
  out="$(git merge-tree --write-tree --name-only "origin/${trunk}" "$ref" 2>/dev/null)" && continue
  files="$(printf '%s\n' "$out" | sed -n '2,/^$/p' | sed '/^$/d')"
  [[ -n "$files" ]] || continue
  found=$((found + 1))
  # shellcheck disable=SC2086
  bash "${SCRIPT_DIR}/ready_conflict_notice.sh" "$branch" $files
done

echo "open pull requests in conflict with ${trunk}: ${found}"
