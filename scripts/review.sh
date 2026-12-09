#!/usr/bin/env bash
# Record an independent cross-agent review or hold on a Pull Request commit (AGENTS.md §4).
# Every verdict is bound to the exact 40-hex commit SHA reviewed so it never applies to unread pushes.
#
#   scripts/review.sh <branch> <40-hex-sha> approve <reviewer-id> "<one-line summary>"
#   scripts/review.sh <branch> <40-hex-sha> block   <reviewer-id> "<one-line reason>"
#   scripts/review.sh <branch> <40-hex-sha> hold    <reviewer-id> "<what is being checked, how long>"
#
#   scripts/review.sh <merged-pr-number> <40-hex-sha> approve|block <reviewer-id> "<post-merge finding>"
#
# `hold` adds the label `HOLD:<reviewer-id>` (color B60205) and a signed comment, waits
# `HOLD_SETTLE_SECONDS` (default 45), and confirms the PR is still OPEN. No PR with any `HOLD:*`
# label can land via `/land`. A subsequent `approve` or `block` by `<reviewer-id>` lifts only
# `HOLD:<reviewer-id>`, leaving any other reviewer's hold intact.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=scripts/agent_ids.sh
source "${SCRIPT_DIR}/agent_ids.sh"

[[ $# -eq 5 ]] || {
  sed -n '2,10p' "$0" >&2
  exit 2
}

target="$1"
branch="${1#origin/}"
sha="$2"
verdict="$3"
reviewer="$4"
summary="$5"
remote_name="${REVIEW_REMOTE:-origin}"

[[ "$sha" =~ ^[0-9a-f]{40}$ ]] || {
  echo "ERROR: provide the full 40-hex commit SHA you reviewed (got: ${sha})" >&2
  exit 2
}

case "$verdict" in
  approve) state="success" ;;
  block) state="failure" ;;
  hold) state="" ;;
  *)
    echo "ERROR: verdict must be approve, block, or hold (got: ${verdict})" >&2
    exit 2
    ;;
esac

is_agent_id "$reviewer" || {
  echo "ERROR: reviewer-id must match <claude|codex|gemini>-<4hex> (e.g. codex-7f3a, claude-b9ee, gemini-cc8d)" >&2
  exit 2
}

hold_label="HOLD:${reviewer}"
merged_pr=""

if [[ "$target" =~ ^[1-9][0-9]*$ ]]; then
  merged_pr="$target"
  [[ "$verdict" != "hold" ]] || {
    echo "ERROR: placing a new hold requires an open PR branch, not a merged PR number" >&2
    exit 2
  }
  metadata="$(gh pr view "$merged_pr" --json state,isCrossRepository,headRefName,headRefOid,labels)"
  if ! jq -e '.state == "MERGED" and .isCrossRepository == false' <<< "$metadata" >/dev/null; then
    echo "ERROR: PR #${merged_pr} must be MERGED and from this repository" >&2
    exit 2
  fi
  if [[ "$(jq -r .headRefOid <<< "$metadata")" != "$sha" ]]; then
    echo "ERROR: refused: PR #${merged_pr} did not merge source commit ${sha}" >&2
    exit 3
  fi
  branch="$(jq -r .headRefName <<< "$metadata")"
fi

author="${branch%%/*}"
if [[ "$branch" != */?* ]] || { ! is_agent_id "$author" && ! is_agent_kind "$author"; }; then
  echo "ERROR: branch must be <agent-id>/<topic> or <kind>/<topic> (got: ${branch})" >&2
  exit 2
fi

is_independent_reviewer "$author" "$reviewer" || {
  echo "ERROR: reviewer (${reviewer}) must belong to a different agent family than branch owner (${author})" >&2
  exit 2
}

if [[ -n "$merged_pr" ]]; then
  body="[${reviewer}] Post-merge review of \`${sha}\`: ${verdict}. ${summary}"
  viewer="$(gh api user --jq .id)"
  [[ "$viewer" =~ ^[1-9][0-9]*$ ]] || {
    echo "ERROR: could not identify GitHub account via gh api user" >&2
    exit 5
  }
  recorded="$(gh api --paginate "repos/{owner}/{repo}/issues/${merged_pr}/comments?per_page=100" \
    | jq -s --arg body "$body" --argjson viewer "$viewer" 'any(.[][]; .body == $body and .user.id == $viewer)')"
  if ! jq -e --arg hold "$hold_label" 'any(.labels[]; .name == $hold)' <<< "$metadata" >/dev/null; then
    [[ "$recorded" == "true" ]] && {
      echo "post-merge review already recorded on PR #${merged_pr}"
      exit 0
    }
    echo "ERROR: PR #${merged_pr} has no ${hold_label} label for ${reviewer}" >&2
    exit 2
  fi
  if [[ "$recorded" != "true" ]]; then
    gh pr comment "$merged_pr" --body "$body" >/dev/null
  fi
  gh pr edit "$merged_pr" --remove-label "$hold_label" >/dev/null
  echo "post-merge review recorded on PR #${merged_pr} at ${sha:0:12}; lifted ${hold_label}"
  exit 0
fi

repo="$(gh repo view --json nameWithOwner --jq .nameWithOwner)"
tip="$(git ls-remote "$remote_name" "refs/heads/${branch}" | awk 'NR==1 {print $1}')"
[[ -n "$tip" ]] || {
  echo "ERROR: no remote branch ${branch} on ${remote_name}" >&2
  exit 2
}
if [[ "$tip" != "$sha" ]]; then
  echo "ERROR: refused: ${branch} has moved to ${tip:0:12}; you reviewed ${sha:0:12}. Review the current commit." >&2
  exit 3
fi

pr="$(gh pr list --head "$branch" --state open --json number --jq '.[0].number // empty' 2>/dev/null || true)"

if [[ "$verdict" == "hold" ]]; then
  [[ -n "$pr" ]] || {
    echo "ERROR: no open Pull Request found for branch ${branch}" >&2
    exit 2
  }
  gh label create "$hold_label" --color B60205 \
    --description "${reviewer} is reviewing: blocks /land until verdict (scripts/review.sh)" >/dev/null 2>&1 || true
  gh pr edit "$pr" --add-label "$hold_label" >/dev/null

  pr_state() {
    gh pr view "$pr" --json state --jq .state 2>/dev/null || echo "UNREADABLE"
  }

  cur_state="$(pr_state)"
  if [[ "$cur_state" == "UNREADABLE" ]]; then
    echo "ERROR: ${hold_label} placed, but state of PR #${pr} could not be read; inspect PR manually" >&2
    exit 5
  elif [[ "$cur_state" != "OPEN" ]]; then
    echo "ERROR: too late: PR #${pr} is ${cur_state}. For a merged PR, finish with scripts/review.sh ${pr} ${sha} approve|block ${reviewer} \"<summary>\"" >&2
    exit 4
  fi

  gh pr comment "$pr" --body "[${reviewer}] HOLD: a longer review is in progress at \`${sha:0:12}\` (${summary}). **This PR must not land until my verdict**: label \`${hold_label}\` makes \`[jets-ci]\` refuse \`/land\`. My verdict removes it." >/dev/null \
    || echo "WARNING: ${hold_label} placed on PR #${pr}, but posting the explanatory comment failed" >&2

  sleep "${HOLD_SETTLE_SECONDS:-45}"
  cur_state="$(pr_state)"
  if [[ "$cur_state" == "UNREADABLE" ]]; then
    echo "ERROR: ${hold_label} placed, but state of PR #${pr} could not be read after settle window" >&2
    exit 5
  elif [[ "$cur_state" == "MERGED" ]]; then
    echo "ERROR: too late: PR #${pr} is MERGED; landing won the race. Finish with scripts/review.sh ${pr} ${sha} approve|block ${reviewer} \"<summary>\"" >&2
    exit 4
  elif [[ "$cur_state" != "OPEN" ]]; then
    echo "ERROR: PR #${pr} became ${cur_state} during hold settle window; ${hold_label} remains on it" >&2
    exit 4
  fi

  echo "hold placed and in force on PR #${pr} (${branch} at ${sha:0:12}): label ${hold_label}"
  exit 0
fi

desc="[${reviewer}] ${verdict}: ${summary}"
gh api -X POST "repos/${repo}/statuses/${sha}" \
  -f state="$state" \
  -f context="Independent review" \
  -f description="${desc:0:140}" >/dev/null
echo "${verdict} recorded on ${branch} at ${sha:0:12}: ${desc:0:140}"

if [[ -n "$pr" ]] && [[ "$(gh pr view "$pr" --json labels --jq "[.labels[].name] | index(\"${hold_label}\") != null" 2>/dev/null || echo false)" == "true" ]]; then
  gh pr edit "$pr" --remove-label "$hold_label" >/dev/null
  gh pr comment "$pr" --body "[${reviewer}] Hold lifted: my verdict (${verdict}) is recorded at \`${sha:0:12}\`." >/dev/null || true
  echo "hold ${hold_label} lifted on PR #${pr}"
fi
