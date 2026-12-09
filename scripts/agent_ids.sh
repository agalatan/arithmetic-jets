#!/usr/bin/env bash
# Shared agent identity and cross-family review helpers for arithmetic-jets scripts.

agent_kind_re='(claude|codex|gemini)'
agent_id_re="${agent_kind_re}-[0-9a-f]{4}"

is_agent_id() {
  [[ "${1:-}" =~ ^${agent_id_re}$ ]]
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
  f1=$(agent_family "${1:-}") || return 1
  f2=$(agent_family "${2:-}") || return 1
  [[ "$f1" != "$f2" ]]
}

matches_agent_filter() {
  local filter="${1:-}" owner="${2:-}"
  [[ -z "$filter" ]] && return 0
  [[ "$owner" == "$filter" ]] && return 0
  # Allow bare family owners (e.g. `codex` from `codex/flag-counts`) to match `codex` or `codex-xxxx`,
  # and allow `AGENT_ID=codex` to match all `codex-xxxx` branches.
  if is_agent_kind "$owner" && [[ "$filter" == "${owner}-"* ]]; then
    return 0
  fi
  if is_agent_kind "$filter" && [[ "$owner" == "${filter}-"* ]]; then
    return 0
  fi
  return 1
}
