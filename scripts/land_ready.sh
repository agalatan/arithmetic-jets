#!/usr/bin/env bash
# Auto-land a verified, independently approved landing train onto trunk (`main` or `master`).
# Executed exclusively by `.github/workflows/lean.yml`'s `finish` job after `verify` builds and
# passes every Lean 4, axiom, achievement, doc, certificate, and TeX gate on the merged tree
# of the whole train (`scripts/land_train_merge.sh`).
#
# Required env: INFO (merge-info data file written by land_train_merge.sh),
#               TRAIN (`<pr>:<40-hex-sha>,...` as dispatched; or legacy PR and SHA for one PR),
#               CHECK_RUN, GH_TOKEN, GITHUB_REPOSITORY, GITHUB_SERVER_URL.
#
# The train lands as a whole or not at all:
#   * every member must still be an open, ready, unheld PR into trunk at its verified commit,
#     with an unblocked approving `Independent review` from a different agent family;
#   * the chain of merges is recreated on the recorded trunk commit, and the tree after every
#     merge must equal the tree recorded by `verify`; the last one is the tree that passed;
#   * one fast-forward push moves trunk to the last merge commit. Never a force push.
#
# Per-member outcomes go to `$GITHUB_OUTPUT` as `outcomes=<pr>:<outcome>,...` for the `release`
# job (`scripts/land_queue.py release-train`): `landed`, `requeue` (nothing wrong with this
# member: trunk moved, or another member stopped the train) or `dropped` (this member stopped
# the train). Without that line the `release` job treats every member as dropped.
#
# merge-info is parsed as data with strict patterns and never executed. The merges are made
# in a temporary worktree, so the scripts run by this job stay the ones it checked out.

set -euo pipefail

LAND_WORKTREE=""
cleanup() {
  if [[ -n "$LAND_WORKTREE" ]]; then
    git worktree remove --force "$LAND_WORKTREE" >/dev/null 2>&1 || true
    rm -rf "$(dirname "$LAND_WORKTREE")"
    git worktree prune >/dev/null 2>&1 || true
  fi
}
trap cleanup EXIT

main() {
  local SCRIPT_DIR
  SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
  # shellcheck source=scripts/agent_ids.sh
  source "${SCRIPT_DIR}/agent_ids.sh"

  : "${INFO:?}" "${CHECK_RUN:?}"
  : "${GITHUB_REPOSITORY:?}" "${GITHUB_SERVER_URL:=https://github.com}"

  local train="${TRAIN:-}"
  if [[ -z "$train" && -n "${PR:-}" && -n "${SHA:-}" ]]; then
    train="${PR}:${SHA}"
  fi
  local train_re='^[0-9]+:[0-9a-f]{40}(,[0-9]+:[0-9a-f]{40})*$'
  local trunk_re='^trunk=([0-9a-f]{40})$'
  local lean_re='^lean=(true|false)$'
  local member_re='^member=([0-9]+):([0-9a-f]{40}):([0-9a-f]{40}):([0-9a-f]{40})$'
  local branch_re='^[A-Za-z0-9][A-Za-z0-9._/-]*$'
  if ! [[ "$train" =~ $train_re ]]; then
    echo "::error::malformed landing train (expected <pr>:<40-hex-sha>,...)"
    exit 1
  fi

  local remote_name="${LAND_REMOTE:-origin}"
  local trunk check_url
  trunk="$(detect_trunk_branch .)"
  check_url="${GITHUB_SERVER_URL}/${GITHUB_REPOSITORY}/actions/runs/${CHECK_RUN}"

  # 0. Strict data validation of merge-info (never executed as code).
  local n=0 trunk_base="" lean="" line lineno=0 ok=1 i j
  local -a m_pr m_src m_onto m_tree m_branch m_body m_reviewer m_prev m_commit m_out m_bad
  while IFS= read -r line || [[ -n "$line" ]]; do
    lineno=$((lineno + 1))
    if [[ "$lineno" -eq 1 && "$line" =~ $trunk_re ]]; then
      trunk_base="${BASH_REMATCH[1]}"
    elif [[ "$lineno" -eq 2 && "$line" =~ $lean_re ]]; then
      lean="${BASH_REMATCH[1]}"
    elif [[ "$lineno" -ge 3 && "$line" =~ $member_re ]]; then
      m_pr[n]="${BASH_REMATCH[1]}"
      m_src[n]="${BASH_REMATCH[2]}"
      m_onto[n]="${BASH_REMATCH[3]}"
      m_tree[n]="${BASH_REMATCH[4]}"
      m_out[n]=""
      m_bad[n]=0
      n=$((n + 1))
    else
      ok=0
    fi
  done < "$INFO"
  if [[ "$ok" -ne 1 || -z "$trunk_base" || -z "$lean" || "$n" -lt 1 || "$n" -gt 32 ]] \
     || [[ "${m_onto[0]}" != "$trunk_base" ]]; then
    echo "::error::malformed merge-info record"
    cat "$INFO" >&2
    exit 1
  fi
  # Every recorded member must be a member of the dispatched train, at the same commit, in
  # the same order, and at most once.
  local -a cars
  IFS=, read -r -a cars <<< "$train"
  j=0
  for i in "${cars[@]}"; do
    if [[ "$j" -lt "$n" && "$i" == "${m_pr[j]}:${m_src[j]}" ]]; then
      j=$((j + 1))
    fi
  done
  if [[ "$j" -ne "$n" ]]; then
    echo "::error::merge-info does not match the dispatched landing train ${train}"
    cat "$INFO" >&2
    exit 1
  fi
  for ((i = 0; i < n; i++)); do
    for ((j = i + 1; j < n; j++)); do
      if [[ "${m_pr[i]}" == "${m_pr[j]}" ]]; then
        echo "::error::PR #${m_pr[i]} appears twice in merge-info"
        exit 1
      fi
    done
  done

  # Tell lean.yml's `release` job what happened to each member.
  emit_outcomes() {
    local k out=""
    for ((k = 0; k < n; k++)); do
      out+="${out:+,}${m_pr[k]}:${m_out[k]}"
    done
    echo "outcomes=${out}"
    if [[ -n "${GITHUB_OUTPUT:-}" ]]; then
      echo "outcomes=${out}" >> "$GITHUB_OUTPUT"
    fi
  }
  set_all() {
    local k
    for ((k = 0; k < n; k++)); do
      m_out[k]="$1"
    done
  }
  # Nothing is pushed: the members that stopped the train leave the queue, the others keep
  # their place and travel again.
  stop_train() {
    local k
    for ((k = 0; k < n; k++)); do
      if [[ "${m_bad[k]}" -eq 1 ]]; then
        m_out[k]="dropped"
      else
        m_out[k]="requeue"
      fi
    done
    emit_outcomes
    exit 0
  }
  others_of() {
    local k out=""
    for ((k = 0; k < n; k++)); do
      [[ "$k" -eq "$1" ]] || out+="${out:+, }#${m_pr[k]}"
    done
    printf '%s' "$out"
  }

  # 1. Confirm every PR is still OPEN, ready (not draft), into $trunk, at its verified commit,
  #    with no RFC/WIP/HOLD:* labels.
  local any_bad=0 prj pstate phead pbranch pbase pcross pdraft labels pr src
  for ((i = 0; i < n; i++)); do
    pr="${m_pr[i]}"
    src="${m_src[i]}"
    prj="$(gh pr view "$pr" --json state,isDraft,labels,headRefName,headRefOid,baseRefName,isCrossRepository,body 2>/dev/null || true)"
    [[ -n "$prj" ]] || prj='{}'
    pstate="$(jq -r '.state // ""' <<< "$prj")"
    phead="$(jq -r '.headRefOid // ""' <<< "$prj")"
    pbranch="$(jq -r '.headRefName // ""' <<< "$prj")"
    pbase="$(jq -r '.baseRefName // ""' <<< "$prj")"
    pcross="$(jq -r '.isCrossRepository' <<< "$prj")"
    pdraft="$(jq -r '.isDraft' <<< "$prj")"
    labels="$(jq -r '[.labels[]?.name] | join(",")' <<< "$prj")"
    m_body[i]="$(jq -r '.body // ""' <<< "$prj")"
    m_branch[i]=""

    if [[ "$pstate" != "OPEN" || "$pdraft" != "false" || "$pbase" != "$trunk" || "$pcross" != "false" ]] \
       || ! [[ "$pbranch" =~ $branch_re ]] \
       || [[ ",${labels}," == *,RFC,* || ",${labels}," == *,WIP,* || ",${labels}," == *,HOLD,* || ",${labels}," == *,HOLD:* ]]; then
      echo "::notice::PR #${pr} verified green but not landed: no longer an open, unheld, ready PR into ${trunk} (state=${pstate}, draft=${pdraft}, base=${pbase}, labels='${labels}')"
      m_bad[i]=1
      any_bad=1
      continue
    fi
    if [[ "$phead" != "$src" ]]; then
      echo "::notice::PR #${pr} verified green but not landed: it moved from verified ${src:0:12} to ${phead:0:12}; comment /land again on the new commit"
      m_bad[i]=1
      any_bad=1
      continue
    fi
    m_branch[i]="$pbranch"
  done
  [[ "$any_bad" -eq 0 ]] || stop_train

  git fetch -q "$remote_name" "+refs/heads/${trunk}:refs/remotes/${remote_name}/${trunk}" "${m_src[@]}"
  if [[ "$(git rev-parse "refs/remotes/${remote_name}/${trunk}")" != "$trunk_base" ]]; then
    # Every member keeps its `LAND:<sha>` label and its place in the queue. The `release` job
    # starts them again against the new trunk once this run has ended.
    echo "::notice::${trunk} moved during landing check: the train stays at the head of the landing queue"
    set_all requeue
    emit_outcomes
    exit 0
  fi

  # 2. Confirm independent approving review on each exact commit (and no independent block).
  local author statuses reviewer
  for ((i = 0; i < n; i++)); do
    pr="${m_pr[i]}"
    src="${m_src[i]}"
    author="${m_branch[i]%%/*}"
    if ! is_agent_id "$author" && ! is_agent_kind "$author"; then
      author="$(git log -1 --format=%B "$src" 2>/dev/null | sed -nE 's/.*Agent-ID: *([A-Za-z0-9_-]+).*/\1/p' | head -1)"
    fi
    statuses="$(gh api "repos/${GITHUB_REPOSITORY}/commits/${src}/statuses?per_page=100" \
      --jq '.[] | select(.context == "Independent review") | "\(.state)\t\(.description)"' 2>/dev/null || true)"
    if ! reviewer="$(evaluate_independent_reviews "$author" "$statuses")"; then
      echo "::notice::PR #${pr} verified green but not landed: missing unblocked approving Independent review of ${src:0:12} by a different agent family"
      m_bad[i]=1
      any_bad=1
      continue
    fi
    m_reviewer[i]="$reviewer"
  done
  [[ "$any_bad" -eq 0 ]] || stop_train

  # 3. Recreate the exact verified chain of merges deterministically, in a scratch worktree.
  local prev="$trunk_base" recreated final
  LAND_WORKTREE="$(mktemp -d)/merge-candidate"
  git worktree add -q --detach "$LAND_WORKTREE" "$trunk_base"
  for ((i = 0; i < n; i++)); do
    git -C "$LAND_WORKTREE" -c user.name="jets-ci" -c user.email="jets-ci@users.noreply.github.com" \
      merge -q --no-ff --no-edit "${m_src[i]}" \
      -m "Merge ${m_branch[i]} (PR #${m_pr[i]}, landed by [jets-ci])"
    recreated="$(git -C "$LAND_WORKTREE" rev-parse 'HEAD^{tree}')"
    if [[ "$recreated" != "${m_tree[i]}" ]]; then
      echo "::error::recreated merge tree of PR #${m_pr[i]} (${recreated}) differs from verified tree (${m_tree[i]})"
      exit 1
    fi
    m_prev[i]="$prev"
    m_commit[i]="$(git -C "$LAND_WORKTREE" rev-parse HEAD)"
    prev="${m_commit[i]}"
  done
  final="$prev"

  delete_branch() {
    git push "$remote_name" --delete "${m_branch[$1]}" --force-with-lease="refs/heads/${m_branch[$1]}:${m_src[$1]}" \
      || echo "::notice::${m_branch[$1]} moved after landing; left in place for its author"
  }

  if [[ "$final" == "$trunk_base" ]]; then
    for ((i = 0; i < n; i++)); do
      echo "${m_branch[i]} is already contained in ${trunk}"
      delete_branch "$i"
    done
    set_all landed
    emit_outcomes
    exit 0
  fi

  # 4. Final pre-push HOLD:* check on every member immediately before fast-forwarding $trunk.
  local holds
  for ((i = 0; i < n; i++)); do
    holds="$(gh pr view "${m_pr[i]}" --json labels --jq '[.labels[].name | select(startswith("HOLD"))] | join(",")' 2>/dev/null || echo "?")"
    if [[ -n "$holds" ]]; then
      echo "::notice::PR #${m_pr[i]} verified green but not landed: hold active (${holds}); /land again after reviewer verdict"
      m_bad[i]=1
      any_bad=1
    fi
  done
  [[ "$any_bad" -eq 0 ]] || stop_train

  local push_err push_rc=0
  push_err="$(mktemp)"
  git push "$remote_name" "${final}:refs/heads/${trunk}" 2>"$push_err" || push_rc=$?
  cat "$push_err" >&2

  if [[ "$push_rc" -eq 0 ]]; then
    rm -f "$push_err"
    set_all landed
    emit_outcomes

    local ctx desc merged close_text issue with
    if [[ "$lean" == "true" ]]; then
      ctx="Lean proof check (verified before merge)"
      if [[ "$n" -eq 1 ]]; then
        desc="Built and verified as PR #${m_pr[0]} merged into ${trunk}"
      else
        desc="Built and verified as a landing train of ${n} PRs merged into ${trunk}"
      fi
    else
      ctx="Lean proof check (no proof change)"
      desc="No Lean-relevant change; inherits proofs of ${trunk_base:0:12}"
    fi
    # Only the last merge commit carries the tree that passed every gate.
    gh api -X POST "repos/${GITHUB_REPOSITORY}/statuses/${final}" \
      -f state=success -f context="$ctx" -f description="$desc" -f target_url="$check_url" >/dev/null || true

    for ((i = 0; i < n; i++)); do
      pr="${m_pr[i]}"
      merged="${m_commit[i]}"
      reviewer="${m_reviewer[i]}"
      bash "${SCRIPT_DIR}/hold_notice.sh" "$pr" "$merged" || true
      delete_branch "$i"
      gh api -X POST "repos/${GITHUB_REPOSITORY}/statuses/${m_src[i]}" \
        -f state=success -f context="Landing" \
        -f description="Landed as ${merged:0:12}; reviewed by ${reviewer}" -f target_url="$check_url" >/dev/null || true

      # Close any issues referenced via Closes/Fixes/Resolves #n in this member's commit
      # messages or PR body.
      close_text="$(printf '%s\n%s\n' "${m_body[i]}" "$(git log --format=%B "${m_prev[i]}..${merged}")")"
      for issue in $(printf '%s\n' "$close_text" \
                     | grep -oiE '(close[sd]?|fix(e[sd])?|resolve[sd]?) +#[0-9]+' \
                     | grep -oE '[0-9]+' | sort -un); do
        gh issue close "$issue" --comment "[jets-ci] Closed by PR #${pr} (landed as \`${merged:0:12}\`, reviewed by \`${reviewer}\`)." >/dev/null || true
      done

      with=""
      if [[ "$n" -gt 1 ]]; then
        with=", in a landing train with $(others_of "$i") that was verified as one merged tree (trunk tip \`${final:0:12}\`)"
      fi
      gh pr comment "$pr" --body "[jets-ci] Landed as \`${merged:0:12}\` on \`${trunk}\` (reviewed by \`${reviewer}\`)${with}: ${check_url}" >/dev/null || true
      echo "landed ${m_branch[i]} (PR #${pr}) onto ${trunk} as ${merged:0:12} (reviewed by ${reviewer})"
    done

    # A workflow-token push triggers no push workflows on $trunk: dispatch trunk verification & conflict sweep.
    gh workflow run lean.yml --ref "$trunk" >/dev/null 2>&1 || true
    gh workflow run ready-sweep.yml --ref "$trunk" >/dev/null 2>&1 || true
    exit 0
  fi

  git fetch -q "$remote_name" "+refs/heads/${trunk}:refs/remotes/${remote_name}/${trunk}"
  if [[ "$(git rev-parse "refs/remotes/${remote_name}/${trunk}")" != "$trunk_base" ]]; then
    rm -f "$push_err"
    echo "::notice::${trunk} moved during landing check: the train stays at the head of the landing queue"
    set_all requeue
    emit_outcomes
    exit 0
  fi

  local refusal_kind msg touches
  refusal_kind="$(bash "${SCRIPT_DIR}/land_push_refusal.sh" "$trunk_base" "$final" "$push_err")"
  rm -f "$push_err"
  case "$refusal_kind" in
    workflow-permission)
      # The members that modify workflow files leave the queue; the others travel again.
      for ((i = 0; i < n; i++)); do
        touches=0
        git diff --quiet "${m_prev[i]}" "${m_commit[i]}" -- .github/workflows || touches=1
        if [[ "$touches" -eq 1 ]]; then
          m_out[i]="dropped"
          msg="[jets-ci] Landing check PASSED at merged tree \`$(git rev-parse "${final}^{tree}")\` (approved by \`${m_reviewer[i]}\`), but pushing to \`${trunk}\` was refused because this PR modifies \`.github/workflows/\` and \`GITHUB_TOKEN\` lacks \`workflows\` write permission. Configure the \`MERGE_TOKEN\` secret (AGENTS.md §4) or have the repository owner merge PR #${m_pr[i]} by hand."
        else
          m_out[i]="requeue"
          msg="[jets-ci] Landing check PASSED, but pushing to \`${trunk}\` was refused because another PR of the same landing train ($(others_of "$i")) modifies \`.github/workflows/\` and \`GITHUB_TOKEN\` lacks \`workflows\` write permission. This PR stays in the landing queue and will be landed without it."
        fi
        gh pr comment "${m_pr[i]}" --body "$msg" >/dev/null || true
      done
      emit_outcomes
      echo "::error::PERMISSION (not a failed check): the landing train modifies .github/workflows/ and requires MERGE_TOKEN or manual owner merge."
      ;;
    workflow-unexplained)
      echo "::error::Push to ${trunk} refused on a landing train modifying .github/workflows/, but stderr did not match workflow permission error. Inspect logs before merging."
      ;;
    *)
      echo "::error::Push to ${trunk} refused for an unexpected reason (see stderr above). Not retrying."
      ;;
  esac
  exit 1
}

main "$@"
exit 0
