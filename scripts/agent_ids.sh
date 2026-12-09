#!/usr/bin/env bash
# Shared agent identity, trunk detection, and cross-family review helpers for arithmetic-jets.

agent_kind_re='(claude|codex|gemini)'
agent_id_re="${agent_kind_re}-[0-9a-f]{4}"

is_agent_id() {
  [[ "${1:-}" =~ ^${agent_id_re}$ ]]
}

# GitHub may send CRLF in a multiline comment. Strip only the line terminator,
# never a carriage return embedded in the command or its agent ID.
land_comment_agent() {
  local body="$1" line
  local -a words
  line="${body%%$'\n'*}"
  read -r -a words <<< "${line%$'\r'}"
  [[ "${words[0]:-}" == /land ]] || return 1
  is_agent_id "${words[1]:-}" || return 1
  printf '%s\n' "${words[1]}"
}

is_agent_kind() {
  [[ "${1:-}" =~ ^${agent_kind_re}$ ]]
}

agent_family() {
  local raw="${1:-}"
  if is_agent_id "$raw"; then
    printf '%s\n' "${raw%%-*}"
    return 0
  elif is_agent_kind "$raw"; then
    printf '%s\n' "$raw"
    return 0
  fi
  return 1
}

is_independent_reviewer() {
  local f1 f2
  f1="$(agent_family "${1:-}")" || return 1
  f2="$(agent_family "${2:-}")" || return 1
  [[ "$f1" != "$f2" ]]
}

matches_agent_filter() {
  local filter="${1:-}" owner="${2:-}"
  [[ -z "$filter" ]] && return 0
  [[ "$owner" == "$filter" ]] && return 0
  if is_agent_kind "$owner" && [[ "$filter" == "${owner}-"* ]]; then
    return 0
  fi
  if is_agent_kind "$filter" && [[ "$owner" == "${filter}-"* ]]; then
    return 0
  fi
  return 1
}

detect_trunk_branch() {
  local dir="${1:-.}" trunk=""
  if [[ -n "${JETS_TRUNK_OVERRIDE:-}" ]]; then
    printf '%s\n' "${JETS_TRUNK_OVERRIDE}"
    return 0
  fi
  if [[ "${SYNC_SKIP_GH:-0}" != "1" ]] && command -v gh >/dev/null 2>&1; then
    trunk="$(gh repo view --json defaultBranchRef --jq .defaultBranchRef.name 2>/dev/null || true)"
  fi
  if [[ -n "$trunk" ]]; then
    printf '%s\n' "$trunk"
    return 0
  fi
  if git -C "$dir" show-ref --verify --quiet refs/remotes/origin/master 2>/dev/null; then
    printf 'master\n'
  elif git -C "$dir" show-ref --verify --quiet refs/remotes/origin/main 2>/dev/null; then
    printf 'main\n'
  else
    local sym
    sym="$(git -C "$dir" symbolic-ref --quiet --short refs/remotes/origin/HEAD 2>/dev/null || true)"
    sym="${sym#origin/}"
    printf '%s\n' "${sym:-main}"
  fi
}

# Validate a `state<TAB>description` commit status line from context `Independent review`.
# Succeeds and prints `<reviewer-id>` iff state == "success", description starts with `[<reviewer-id>]`
# (`is_agent_id`), and `<reviewer-id>` belongs to a different agent family than `<branch-owner>`.
approved_reviewer() {
  local owner="${1:-}" review="${2:-}" reviewer
  [[ "$review" == success$'\t'* ]] || return 1
  review="${review#*$'\t'}"
  [[ "$review" =~ ^\[(${agent_id_re})\] ]] || return 1
  reviewer="${BASH_REMATCH[1]}"
  is_independent_reviewer "$owner" "$reviewer" || return 1
  printf '%s\n' "$reviewer"
}

# Read GitHub commit statuses (`state<TAB>description`, newest first) from stdin and emit
# the latest verdict (`success [<reviewer-id>]` or `failure [<reviewer-id>]`) per independent reviewer.
independent_verdicts() {
  local author="${1:-}" seen=" " state description reviewer
  while IFS=$'\t' read -r state description; do
    [[ "$state" == "success" || "$state" == "failure" ]] || continue
    [[ "$description" =~ ^\[(${agent_id_re})\] ]] || continue
    reviewer="${BASH_REMATCH[1]}"
    is_independent_reviewer "$author" "$reviewer" || continue
    [[ "$seen" == *" ${reviewer} "* ]] && continue
    seen+="${reviewer} "
    printf '%s [%s]\n' "$state" "$reviewer"
  done
}

# Given newline-separated `state<TAB>description` commit statuses (newest first), succeed and
# print `<reviewer-id>` iff at least one independent reviewer's latest verdict is `success`
# AND no independent reviewer's latest verdict is `failure`.
 evaluate_independent_reviews() {
  local author="${1:-}" statuses="${2:-}" verdicts first_approver="" line
  verdicts="$(independent_verdicts "$author" <<< "$statuses")"
  [[ -n "$verdicts" ]] || return 1
  while IFS= read -r line; do
    [[ -z "$line" ]] && continue
    if [[ "$line" == failure\ \[* ]]; then
      return 1
    fi
    if [[ -z "$first_approver" && "$line" =~ ^success\ \[(${agent_id_re})\]$ ]]; then
      first_approver="${BASH_REMATCH[1]}"
    fi
  done <<< "$verdicts"
  [[ -n "$first_approver" ]] || return 1
  printf '%s\n' "$first_approver"
}
