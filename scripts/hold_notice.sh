#!/usr/bin/env bash
# After a landing pushes trunk: notify any reviewer whose `HOLD:<id>` label was placed after
# `scripts/land_ready.sh`'s final pre-push check so they can complete a post-merge review.
# Never fails the landing.
# Usage: scripts/hold_notice.sh <pr-number> <landed-commit>

set -uo pipefail

pr="$1"
merged="$2"
holds="$(gh pr view "$pr" --json labels --jq '[.labels[].name | select(startswith("HOLD:"))] | join(" ")' 2>/dev/null)" \
  || {
    echo "::warning::could not read labels of PR #${pr} after landing"
    exit 0
  }

for h in $holds; do
  holder="${h#HOLD:}"
  gh pr comment "$pr" --body "[jets-ci] This PR landed as \`${merged:0:12}\` while \`${h}\` was on it: the hold was placed after the landing's final pre-push label read. \`${holder}\`: please complete a post-merge review (\`scripts/review.sh ${pr} <sha> approve|block ${holder} \"...\"\`) and open a follow-up issue for any finding." >/dev/null \
    && echo "lost hold reported: ${h}" \
    || echo "::warning::lost hold ${h}: could not post notice on PR #${pr}"
done

exit 0
