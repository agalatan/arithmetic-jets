#!/usr/bin/env bash
# Auto-land a verified, independently approved Pull Request onto trunk (`main` or `master`).
# Executed exclusively by `.github/workflows/lean.yml`'s `finish` job after `verify` builds and
# passes every Lean 4, axiom, achievement, doc, certificate, and TeX gate on the merged tree.
#
# Required env: INFO (5-line merge-info data file), BRANCH, PR, SHA, CHECK_RUN,
#               GH_TOKEN, GITHUB_REPOSITORY, GITHUB_SERVER_URL.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=scripts/agent_ids.sh
source "${SCRIPT_DIR}/agent_ids.sh"

: "${INFO:?}" "${BRANCH:?}" "${PR:?}" "${SHA:?}" "${CHECK_RUN:?}"
: "${GITHUB_REPOSITORY:?}" "${GITHUB_SERVER_URL:=https://github.com}"

# Tell lean.yml's `release` job what happened, so the landing queue can react.
outcome() {
  if [[ -n "${GITHUB_OUTPUT:-}" ]]; then
    echo "outcome=$1" >> "$GITHUB_OUTPUT"
  fi
}

remote_name="${LAND_REMOTE:-origin}"
trunk="$(detect_trunk_branch .)"
check_url="${GITHUB_SERVER_URL}/${GITHUB_REPOSITORY}/actions/runs/${CHECK_RUN}"

# 0. Strict 5-line data validation on merge-info (never executed as code).
field() {
  grep -E "^$1=$2\$" "$INFO" | head -1 | cut -d= -f2
}
base="$(field base '[0-9a-f]{40}')"
source_sha="$(field source '[0-9a-f]{40}')"
tree="$(field tree '[0-9a-f]{40}')"
lean="$(field lean '(true|false)')"
pr_rec="$(field pr '[0-9]+')"

if [[ -z "${base}${source_sha}${tree}${lean}${pr_rec}" ]] \
   || [[ "$(grep -cE '^(base|source|tree|lean|pr)=' "$INFO")" != "5" ]] \
   || [[ "$(wc -l < "$INFO" | tr -d '[:space:]')" != "5" ]]; then
  echo "::error::malformed merge-info record"
  cat "$INFO" >&2
  exit 1
fi
[[ "$source_sha" == "$SHA" ]] || {
  echo "::error::verified commit ${source_sha:0:12} does not match requested ${SHA:0:12}"
  exit 1
}
[[ "$pr_rec" == "$PR" ]] || {
  echo "::error::verified PR #${pr_rec} does not match requested PR #${PR}"
  exit 1
}

# 1. Confirm PR is still OPEN, ready (not draft), into $trunk, at $source_sha, with no RFC/WIP/HOLD:* labels.
prj="$(gh pr view "$PR" --json state,isDraft,labels,headRefName,headRefOid,baseRefName,isCrossRepository,body)"
pstate="$(jq -r .state <<< "$prj")"
phead="$(jq -r .headRefOid <<< "$prj")"
pbranch="$(jq -r .headRefName <<< "$prj")"
pbase="$(jq -r .baseRefName <<< "$prj")"
pcross="$(jq -r .isCrossRepository <<< "$prj")"
pdraft="$(jq -r .isDraft <<< "$prj")"
pbody="$(jq -r '.body // ""' <<< "$prj")"
labels="$(jq -r '[.labels[].name] | join(",")' <<< "$prj")"

if [[ "$pstate" != "OPEN" || "$pdraft" != "false" || "$pbase" != "$trunk" || "$pcross" != "false" || "$pbranch" != "$BRANCH" ]] \
   || [[ ",${labels}," == *,RFC,* || ",${labels}," == *,WIP,* || ",${labels}," == *,HOLD:* ]]; then
  echo "::notice::PR #${PR} verified green but not landed: no longer an open, unheld, ready PR of ${BRANCH} into ${trunk} (state=${pstate}, draft=${pdraft}, base=${pbase}, labels='${labels}')"
  exit 0
fi
if [[ "$phead" != "$source_sha" ]]; then
  echo "::notice::PR #${PR} moved from verified ${source_sha:0:12} to ${phead:0:12}; comment /land again on the new commit"
  exit 0
fi

# 2. Confirm independent approving review on exact $source_sha (and no independent block).
author="${BRANCH%%/*}"
if ! is_agent_id "$author" && ! is_agent_kind "$author"; then
  author="$(git log -1 --format=%B "$source_sha" 2>/dev/null | sed -nE 's/.*Agent-ID: *([A-Za-z0-9_-]+).*/\1/p' | head -1)"
fi
statuses="$(gh api "repos/${GITHUB_REPOSITORY}/commits/${source_sha}/statuses?per_page=100" \
  --jq '.[] | select(.context == "Independent review") | "\(.state)\t\(.description)"' 2>/dev/null || true)"
if ! reviewer="$(evaluate_independent_reviews "$author" "$statuses")"; then
  echo "::notice::PR #${PR} verified green but not landed: missing unblocked approving Independent review of ${source_sha:0:12} by a different agent family"
  exit 0
fi

# 3. Recreate the exact verified merge tree deterministically.
git config user.name "jets-ci"
git config user.email "jets-ci@users.noreply.github.com"
git fetch -q "$remote_name" "$trunk" "$source_sha"
git checkout -q -B merge-candidate "$base"
git merge -q --no-ff --no-edit "$source_sha" -m "Merge ${BRANCH} (PR #${PR}, landed by [jets-ci])"

recreated_tree="$(git rev-parse 'HEAD^{tree}')"
[[ "$recreated_tree" == "$tree" ]] || {
  echo "::error::recreated merge tree (${recreated_tree}) differs from verified tree (${tree})"
  exit 1
}

delete_branch() {
  git push "$remote_name" --delete "${BRANCH}" --force-with-lease="refs/heads/${BRANCH}:${source_sha}" \
    || echo "::notice::${BRANCH} moved after landing; left in place for its author"
}

if [[ "$(git rev-parse merge-candidate)" == "$base" ]]; then
  echo "${BRANCH} is already contained in ${trunk}"
  delete_branch
  outcome landed
  exit 0
fi

# 4. Final pre-push HOLD:* check immediately before fast-forwarding $trunk.
holds="$(gh pr view "$PR" --json labels --jq '[.labels[].name | select(startswith("HOLD:"))] | join(",")' 2>/dev/null || echo "?")"
if [[ -n "$holds" ]]; then
  echo "::notice::PR #${PR} verified green but not landed: hold active (${holds}); /land again after reviewer verdict"
  exit 0
fi

push_err="$(mktemp)"
push_rc=0
git push "$remote_name" "merge-candidate:${trunk}" 2>"$push_err" || push_rc=$?
cat "$push_err" >&2

if [[ "$push_rc" -eq 0 ]]; then
  rm -f "$push_err"
  merged="$(git rev-parse merge-candidate)"
  bash "${SCRIPT_DIR}/hold_notice.sh" "$PR" "$merged" || true
  delete_branch

  if [[ "$lean" == "true" ]]; then
    ctx="Lean proof check (verified before merge)"
    desc="Built and verified as PR #${PR} merged into ${trunk}"
  else
    ctx="Lean proof check (no proof change)"
    desc="No Lean-relevant change; inherits proofs of ${base:0:12}"
  fi
  gh api -X POST "repos/${GITHUB_REPOSITORY}/statuses/${merged}" \
    -f state=success -f context="$ctx" -f description="$desc" -f target_url="$check_url" >/dev/null || true
  gh api -X POST "repos/${GITHUB_REPOSITORY}/statuses/${source_sha}" \
    -f state=success -f context="Landing" \
    -f description="Landed as ${merged:0:12}; reviewed by ${reviewer}" -f target_url="$check_url" >/dev/null || true

  # Close any issues referenced via Closes/Fixes/Resolves #n in commit messages or PR body.
  close_text="$(printf '%s\n%s\n' "$pbody" "$(git log --format=%B "${base}..merge-candidate")")"
  for n in $(printf '%s\n' "$close_text" \
             | grep -oiE '(close[sd]?|fix(e[sd])?|resolve[sd]?) +#[0-9]+' \
             | grep -oE '[0-9]+' | sort -un); do
    gh issue close "$n" --comment "[jets-ci] Closed by PR #${PR} (landed as \`${merged:0:12}\`, reviewed by \`${reviewer}\`)." >/dev/null || true
  done

  # A workflow-token push triggers no push workflows on $trunk: dispatch trunk verification & conflict sweep.
  gh workflow run lean.yml --ref "$trunk" >/dev/null 2>&1 || true
  gh workflow run ready-sweep.yml --ref "$trunk" >/dev/null 2>&1 || true
  gh pr comment "$PR" --body "[jets-ci] Landed as \`${merged:0:12}\` on \`${trunk}\` (reviewed by \`${reviewer}\`): ${check_url}" >/dev/null || true
  echo "landed ${BRANCH} (PR #${PR}) onto ${trunk} as ${merged:0:12} (reviewed by ${reviewer})"
  outcome landed
  exit 0
fi

git fetch -q "$remote_name" "$trunk"
if [[ "$(git rev-parse "${remote_name}/${trunk}")" != "$base" ]]; then
  rm -f "$push_err"
  # The PR keeps its `LAND:<sha>` label and its place at the head of the queue. The `release`
  # job starts it again against the new trunk once this run has ended.
  echo "::notice::${trunk} moved during landing check: PR #${PR} stays first in the landing queue"
  outcome requeue
  exit 0
fi

refusal_kind="$(bash "${SCRIPT_DIR}/land_push_refusal.sh" "$base" merge-candidate "$push_err")"
rm -f "$push_err"
case "$refusal_kind" in
  workflow-permission)
    msg="[jets-ci] Landing check PASSED at merged tree \`$(git rev-parse 'merge-candidate^{tree}')\` (approved by \`${reviewer}\`), but pushing to \`${trunk}\` was refused because this PR modifies \`.github/workflows/\` and \`GITHUB_TOKEN\` lacks \`workflows\` write permission. Configure the \`MERGE_TOKEN\` secret (AGENTS.md §4) or have the repository owner merge PR #${PR} by hand."
    gh pr comment "$PR" --body "$msg" >/dev/null || true
    echo "::error::PERMISSION (not a failed check): PR #${PR} modifies .github/workflows/ and requires MERGE_TOKEN or manual owner merge."
    ;;
  workflow-unexplained)
    echo "::error::Push to ${trunk} refused on a PR modifying .github/workflows/, but stderr did not match workflow permission error. Inspect logs before merging."
    ;;
  *)
    echo "::error::Push to ${trunk} refused for an unexpected reason (see stderr above). Not retrying."
    ;;
esac
exit 1
