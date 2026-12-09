#!/usr/bin/env bash
# Fetch `origin`, fast-forward the local trunk ref (`master` or `main`), and audit remote agent
# branches for CI status, open PRs, `RFC`/`WIP`/`HOLD:*` labels, independent reviews, and conflicts.
#
# Safe to run from the primary checkout or from any linked `git worktree`:
#   AGENT_ID=gemini-cc8d scripts/sync_master.sh
#   scripts/sync_master.sh --status
#   scripts/sync_master.sh --trunk

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=scripts/agent_ids.sh
source "${SCRIPT_DIR}/agent_ids.sh"

MAIN="$(git -C "${SCRIPT_DIR}/.." rev-parse --show-toplevel)"
AGENT="${AGENT_ID:-}"

PRIMARY_MAIN="$(cd "$(dirname "$(git -C "${SCRIPT_DIR}/.." rev-parse --path-format=absolute --git-common-dir)")" && pwd -P)"

status_only() {
  local trunk remote_sha local_sha remote_full built
  trunk="$(detect_trunk_branch "$MAIN")"
  remote_sha="$(git -C "$MAIN" rev-parse --short "origin/${trunk}" 2>/dev/null || echo "unknown")"
  local_sha="$(git -C "$MAIN" rev-parse --short "refs/heads/${trunk}" 2>/dev/null || echo "unset")"
  echo "trunk = ${trunk} (local = ${local_sha}, origin/${trunk} = ${remote_sha})"
  remote_full="$(git -C "$PRIMARY_MAIN" rev-parse "origin/${trunk}" 2>/dev/null || true)"
  built="$(cat "${PRIMARY_MAIN}/.lake/trunk-cache/built-commit" 2>/dev/null || true)"
  if [[ -n "$built" && "$built" == "$remote_full" ]]; then
    echo "local build cache (.lake/trunk-cache): ${trunk} ${built:0:7}, current"
  elif [[ -n "$built" ]]; then
    echo "local build cache (.lake/trunk-cache): ${trunk} ${built:0:7}; origin/${trunk} is ${remote_sha}"
  else
    echo "local build cache (.lake/trunk-cache): none published yet"
  fi
}

packages_check() {
  local top msg
  top="$(git rev-parse --show-toplevel 2>/dev/null || true)"
  [[ -n "$top" && "$top" != "$PRIMARY_MAIN" && -f "${top}/lake-manifest.json" && -e "${top}/.lake/packages" ]] || return 0
  if ! msg="$(bash "${SCRIPT_DIR}/package_store.sh" --check-pins "$top" 2>&1)"; then
    echo "ACTION: ${top}: ${msg}"
    echo "        Before any lake command run: (cd ${top} && scripts/package_store.sh --if-needed)"
  fi
}

owner_of() {
  local b="$1" trunk="$2" c id
  if [[ "$b" =~ ^(${agent_id_re})/ ]]; then
    printf '%s\n' "${BASH_REMATCH[1]}"
    return 0
  fi
  if [[ "$b" =~ ^(ready|work|cloud)/(${agent_id_re})- ]]; then
    printf '%s\n' "${BASH_REMATCH[2]}"
    return 0
  fi
  if [[ "$b" =~ ^(${agent_kind_re})/([0-9a-f]{4})- ]]; then
    printf '%s-%s\n' "${BASH_REMATCH[1]}" "${BASH_REMATCH[2]}"
    return 0
  fi
  for c in $(git -C "$MAIN" rev-list --reverse "origin/${trunk}..origin/${b}" 2>/dev/null); do
    id="$(git -C "$MAIN" log -1 --format=%B "$c" | sed -n 's/.*Agent-ID: *\([A-Za-z0-9_-]*\).*/\1/p' | head -1)"
    if [[ -n "$id" ]]; then
      printf '%s\n' "$id"
      return 0
    fi
  done
  if [[ "$b" =~ ^(${agent_kind_re})/ ]]; then
    printf '%s\n' "${BASH_REMATCH[1]}"
    return 0
  fi
  id="$(git -C "$MAIN" log -1 --format=%B "origin/${b}" 2>/dev/null | sed -n 's/.*Agent-ID: *\([A-Za-z0-9_-]*\).*/\1/p' | head -1)"
  printf '%s\n' "${id:-?}"
}

audit_branches() {
  local trunk="$1"
  set +e +o pipefail
  echo
  echo "================================ YOUR BRANCHES: AUDIT ================================"
  if [[ -n "$AGENT" ]]; then
    echo "Agent: ${AGENT} | Trunk: origin/${trunk} (never push to ${trunk}; never run gh pr merge)."
  else
    echo "!! AGENT_ID is not set, so this lists EVERY agent's branches. Run as:"
    echo "!!   AGENT_ID=<kind-4hex> scripts/sync_master.sh"
    echo "!! and act only on YOUR branches."
  fi

  local runs="" prs="" gh_enabled=0
  if [[ "${SYNC_SKIP_GH:-0}" != "1" ]] && command -v gh >/dev/null 2>&1; then
    gh_enabled=1
    runs="$(gh run list --workflow lean.yml --limit 100 \
      --json headBranch,headSha,conclusion,status,databaseId \
      --jq '[.[] | select((.conclusion // "") != "skipped")] | group_by(.headBranch) | map(max_by(.databaseId)) | .[] | "\(.headBranch)\t\(.headSha)\t\(.status)\t\(if (.conclusion // "") == "" then "-" else .conclusion end)\t\(.databaseId)"' \
      2>/dev/null || true)"
    prs="$(gh pr list --state open --limit 100 \
      --json number,headRefName,isDraft,labels,headRefOid \
      --jq '.[] | [.headRefName, (.number|tostring), (.isDraft|tostring), ([.labels[].name] | join(",") | if . == "" then "-" else . end), .headRefOid] | @tsv' \
      2>/dev/null || true)"
  fi

  local found=0 todo=0 b own tip behind conflict line sha st concl run_id pr_line prn prd prl prsha
  local state action statuses verdicts rev_summary approver wf_diff
  while IFS= read -r b; do
    [[ -z "$b" ]] && continue
    own="$(owner_of "$b" "$trunk")"
    matches_agent_filter "$AGENT" "$own" || continue
    found=1
    tip="$(git -C "$MAIN" rev-parse "origin/${b}")"

    if git -C "$MAIN" merge-base --is-ancestor "$tip" "origin/${trunk}" 2>/dev/null; then
      echo "  ${b} [${own}]: already in ${trunk}"
      echo "      -> ACTION: clean up merged branch: git push origin --delete ${b} (and remove local worktree/branch, AGENTS.md §6)"
      todo=$((todo + 1))
      continue
    fi

    behind="$(git -C "$MAIN" rev-list --count "${tip}..origin/${trunk}" 2>/dev/null || echo 0)"
    conflict=""
    if ! git -C "$MAIN" merge-tree --write-tree "origin/${trunk}" "$tip" >/dev/null 2>&1; then
      conflict="$(git -C "$MAIN" merge-tree --write-tree --name-only "origin/${trunk}" "$tip" \
        2>/dev/null | sed -n '2,/^$/p' | sed '/^$/d' | head -6 | tr '\n' ' ')"
      conflict="${conflict:-overlapping changes }"
    fi

    line=""
    [[ -n "$runs" ]] && line="$(printf '%s\n' "$runs" | awk -F '\t' -v b="$b" '$1 == b {print; exit}')"
    pr_line=""
    [[ -n "$prs" ]] && pr_line="$(printf '%s\n' "$prs" | awk -F '\t' -v b="$b" '$1 == b {print; exit}')"

    prn=""; prd=""; prl=""; prsha=""
    [[ -n "$pr_line" ]] && IFS=$'\t' read -r _ prn prd prl prsha <<< "$pr_line"
    [[ "$prl" == "-" ]] && prl=""

    sha=""; st=""; concl=""; run_id=""
    action=""
    if [[ -z "$line" ]]; then
      state="CI check not found/offline"
    else
      IFS=$'\t' read -r _ sha st concl run_id <<< "$line"
      if [[ "$st" != "completed" ]]; then
        state="CI ${st} (run ${run_id})"
      elif [[ "$concl" == "success" ]]; then
        state="CI GREEN (run ${run_id})"
      else
        state="CI RED: ${concl} (run ${run_id})"
        if [[ "$sha" == "$tip" ]]; then
          action="inspect failed check (gh run view ${run_id} --log-failed), merge origin/${trunk}, fix, and push ${b} again"
        fi
      fi
      [[ -n "$sha" && "$sha" != "$tip" ]] && state="${state} [older commit]"
    fi

    verdicts=""
    approver=""
    if [[ -n "$prn" ]]; then
      if [[ "$gh_enabled" -eq 1 && "$prsha" == "$tip" ]]; then
        statuses="$(gh api "repos/{owner}/{repo}/commits/${prsha}/statuses?per_page=100" \
          --jq '.[] | select(.context == "Independent review") | "\(.state)\t\(.description)"' 2>/dev/null || true)"
        verdicts="$(independent_verdicts "$own" <<< "$statuses")"
        approver="$(evaluate_independent_reviews "$own" "$statuses" 2>/dev/null || true)"
      fi
      rev_summary="${verdicts//$'\n'/, }"
      state="${state}; PR #${prn}${prd:+ $([[ "$prd" == "true" ]] && echo "[draft]" || echo "[ready]")}${prl:+ [${prl}]}; review: ${rev_summary:-none}"
    fi

    if [[ -n "$conflict" ]]; then
      action="CONFLICT with ${trunk} in: ${conflict}-> run 'git merge origin/${trunk}' (never force-push), resolve carefully, re-run verification scripts, and push ${b} (never merge into ${trunk} yourself)"
    elif [[ -n "$prn" ]]; then
      if [[ ",${prl}," == *,HOLD:* || ",${prl}," == *,HOLD,* ]]; then
        [[ -z "$action" ]] && action="PR #${prn} is on HOLD (${prl}): wait for the reviewer's verdict via scripts/review.sh (do NOT /land)"
      elif [[ "$prd" == "true" ]]; then
        if [[ -z "$action" ]]; then
          action="PR #${prn} is a DRAFT (never leave PRs as drafts — draft PRs break merge/landing scripts): run 'gh pr ready ${prn}' immediately (use WIP/RFC labels if work is still unfinished)"
        fi
      elif [[ ",${prl}," == *,RFC,* || ",${prl}," == *,WIP,* ]]; then
        if [[ -z "$action" ]]; then
          action="PR #${prn} is pending (RFC/WIP): when ready for review, remove RFC/WIP labels"
        fi
      elif [[ "$prsha" != "$tip" ]]; then
        action="PR #${prn} head changed during sync. Run sync_master.sh again before reviewing or landing"
      elif [[ "$verdicts" == *"failure ["* ]]; then
        [[ -z "$action" ]] && action="PR #${prn} is blocked by Independent review (${rev_summary}): address comments, push a fix, and request re-review"
      elif [[ -n "$approver" && "$st" == "completed" && "$concl" == "success" && "$sha" == "$tip" ]]; then
        git -C "$MAIN" diff --quiet "origin/${trunk}...${tip}" -- .github/workflows/
        wf_diff=$?
        if [[ "$wf_diff" -eq 1 ]]; then
          action="PR #${prn} is GREEN and approved by ${approver} (touches .github/workflows/): comment '/land <your-agent-id>' if MERGE_TOKEN is set, or let the user merge by hand (never run gh pr merge)"
        else
          action="PR #${prn} is GREEN and approved by ${approver}: comment '/land <your-agent-id>' on PR #${prn} to auto-land via [jets-ci] (never run gh pr merge)"
        fi
      elif [[ -z "$action" && -n "$approver" ]]; then
        action="PR #${prn} approved by ${approver} awaits CI on ${tip:0:12}"
      elif [[ -z "$action" ]]; then
        action="PR #${prn} awaits Independent review on ${tip:0:12} by a different agent family (scripts/review.sh; AGENTS.md §4)"
      fi
    elif [[ -z "$action" ]]; then
      action="no open PR: open a non-draft ready PR against ${trunk} ('gh pr create --base ${trunk} --head ${b}', never --draft) when ready, and NEVER push or merge directly into ${trunk}"
    fi

    echo "  ${b} [${own}]: ${state}, ${behind} behind ${trunk}"
    if [[ -n "$action" ]]; then
      echo "      -> ACTION: ${action}"
      todo=$((todo + 1))
    fi
  done < <(git -C "$MAIN" for-each-ref --format='%(refname:short)' refs/remotes/origin | sed -n 's#^origin/##p' | grep -vE '^(master|main|staging|HEAD)$')

  if [[ "$found" -eq 0 ]]; then
    echo "  (no remote branches matching filter)"
  elif [[ "$todo" -gt 0 ]]; then
    echo "!! ${todo} branch(es) above have ACTION items. Address your branches' ACTION lines before starting new work."
  else
    echo "  All audited branches are clean and waiting on CI or user merge."
  fi
  echo "======================================================================================"
}

if [[ "${1:-}" == "--trunk" ]]; then
  detect_trunk_branch "$MAIN"
  exit 0
fi

if [[ "${1:-}" == "--status" ]]; then
  status_only
  exit 0
fi

git -C "$MAIN" fetch --prune origin
TRUNK="$(detect_trunk_branch "$MAIN")"

WT="$(git -C "$MAIN" worktree list --porcelain | awk -v ref="refs/heads/${TRUNK}" '/^worktree /{w=substr($0, 10)} /^branch /{if (substr($0, 8) == ref) print w}')"

if [[ -z "$WT" ]]; then
  git -C "$MAIN" fetch origin "${TRUNK}:${TRUNK}"
elif [[ -z "$(git -C "$WT" status --porcelain --untracked-files=no)" ]]; then
  git -C "$WT" merge --ff-only "origin/${TRUNK}" >/dev/null
else
  echo "ERROR: ${TRUNK} is checked out in ${WT} with local tracked changes; refusing to touch it. Report this to the user." >&2
  exit 1
fi

echo "${TRUNK} = $(git -C "$MAIN" rev-parse --short "refs/heads/${TRUNK}") (origin/${TRUNK} = $(git -C "$MAIN" rev-parse --short "origin/${TRUNK}"))"
packages_check
audit_branches "$TRUNK"
