#!/usr/bin/env bash
# Build the merged tree of a landing train on top of the current trunk (`main` or `master`).
# Executed by the `verify` job of `.github/workflows/lean.yml` in a landing run, before the
# verification gates. Every gate then runs once, on the tree left in the working directory.
#
# Required env:
#   TRAIN           `<pr>:<40-hex-sha>,<pr>:<40-hex-sha>,...` in landing order
#   MERGE_INFO_OUT  file to write: the record `scripts/land_ready.sh` lands from
#   PLAN_OUT        file to write: one `<pr>:<sha>:<status>` line per member, for the
#                   `release` job (`scripts/land_queue.py release-train`)
#   GH_TOKEN, GITHUB_REPOSITORY (for `gh`)
#
# For each member, in order: `refs/pull/<pr>/head` must still be the pinned commit and the PR
# must be an open same-repository PR with a plain branch name; then the commit is merged with
# `--no-ff`. A member that cannot be merged is skipped and the train goes on without it:
#
#   skipped-moved           the PR head is no longer the pinned commit
#   skipped-invalid         the PR is closed, comes from a fork, or cannot be read
#   skipped-conflict        it conflicts with trunk (reported by ready_conflict_notice.sh)
#   skipped-train-conflict  it merges into trunk alone, but not after the members ahead of it
#
# merge-info format (data only; it is never executed):
#   trunk=<40-hex trunk commit the train starts from>
#   lean=true
#   member=<pr>:<source sha>:<commit it was merged onto>:<tree after its merge>   (in order)
#
# Only the PR number, commit and branch name of a PR are used, each checked against a strict
# pattern first. Nothing from a PR is executed here.

set -euo pipefail

main() {
  local script_dir helpers remote trunk base train_re branch_re
  script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
  : "${TRAIN:?}" "${MERGE_INFO_OUT:?}" "${PLAN_OUT:?}"

  train_re='^[0-9]+:[0-9a-f]{40}(,[0-9]+:[0-9a-f]{40})*$'
  branch_re='^[A-Za-z0-9][A-Za-z0-9._/-]*$'
  : > "$PLAN_OUT"
  rm -f "$MERGE_INFO_OUT"
  if ! [[ "$TRAIN" =~ $train_re ]]; then
    echo "::error::malformed landing train (expected <pr>:<40-hex-sha>,...)"
    exit 1
  fi

  # The working tree changes under this script as members are merged. Use copies of the
  # helpers taken now, from the checkout the run started on.
  helpers="$(mktemp -d)"
  cp "${script_dir}/agent_ids.sh" "${script_dir}/ready_conflict_notice.sh" "$helpers/"
  # shellcheck source=scripts/agent_ids.sh
  source "${helpers}/agent_ids.sh"

  remote="${LAND_REMOTE:-origin}"
  trunk="$(detect_trunk_branch .)"
  git config user.name "jets-ci"
  git config user.email "jets-ci@users.noreply.github.com"
  git fetch -q "$remote" "+refs/heads/${trunk}:refs/remotes/${remote}/${trunk}"
  base="$(git rev-parse "refs/remotes/${remote}/${trunk}")"
  git checkout -q -B merge-candidate "$base"

  local cars car pr sha head prj state cross branch onto files seen=" " merged=0
  local records=""
  IFS=, read -r -a cars <<< "$TRAIN"
  for car in "${cars[@]}"; do
    pr="${car%%:*}"
    sha="${car#*:}"
    if [[ "$seen" == *" ${pr} "* ]]; then
      echo "::error::PR #${pr} appears twice in the landing train"
      exit 1
    fi
    seen+="${pr} "

    if ! git fetch -q "$remote" "+refs/pull/${pr}/head:refs/jets-train/${pr}" 2>/dev/null; then
      echo "::warning::PR #${pr}: cannot fetch refs/pull/${pr}/head; skipped"
      echo "${pr}:${sha}:skipped-invalid" >> "$PLAN_OUT"
      continue
    fi
    head="$(git rev-parse "refs/jets-train/${pr}")"
    if [[ "$head" != "$sha" ]]; then
      echo "::warning::PR #${pr} moved from ${sha:0:12} to ${head:0:12}; skipped"
      echo "${pr}:${sha}:skipped-moved" >> "$PLAN_OUT"
      continue
    fi

    prj="$(gh pr view "$pr" --json state,headRefName,isCrossRepository 2>/dev/null || true)"
    [[ -n "$prj" ]] || prj='{}'
    state="$(jq -r '.state // ""' <<< "$prj" 2>/dev/null || true)"
    cross="$(jq -r '.isCrossRepository' <<< "$prj" 2>/dev/null || true)"
    branch="$(jq -r '.headRefName // ""' <<< "$prj" 2>/dev/null || true)"
    if [[ "$state" != "OPEN" || "$cross" != "false" ]] || ! [[ "$branch" =~ $branch_re ]]; then
      echo "::warning::PR #${pr} is not an open same-repository PR with a plain branch name; skipped"
      echo "${pr}:${sha}:skipped-invalid" >> "$PLAN_OUT"
      continue
    fi

    onto="$(git rev-parse HEAD)"
    if git merge -q --no-ff --no-edit "$sha" -m "Merge ${branch} (PR #${pr}, landed by [jets-ci])"; then
      records+="member=${pr}:${sha}:${onto}:$(git rev-parse 'HEAD^{tree}')"$'\n'
      echo "${pr}:${sha}:merged" >> "$PLAN_OUT"
      merged=$((merged + 1))
      continue
    fi

    files="$(git diff --name-only --diff-filter=U)"
    git merge --abort
    if [[ "$onto" != "$base" ]] && git merge-tree --write-tree "$base" "$sha" >/dev/null 2>&1; then
      # Clean against trunk alone: the conflict is with a member ahead of it in this train.
      # It stays queued and is tried again once those members have landed or left.
      echo "::warning::PR #${pr} conflicts with an earlier member of this train; it stays queued"
      echo "${pr}:${sha}:skipped-train-conflict" >> "$PLAN_OUT"
      continue
    fi
    git fetch -q "$remote" "+refs/heads/${branch}:refs/remotes/${remote}/${branch}" 2>/dev/null || true
    # shellcheck disable=SC2086
    bash "${helpers}/ready_conflict_notice.sh" "$branch" $files || true
    echo "${pr}:${sha}:skipped-conflict" >> "$PLAN_OUT"
  done

  if [[ "$merged" -eq 0 ]]; then
    echo "::error::no member of the landing train could be merged into ${trunk}"
    exit 1
  fi

  git log --oneline -n $((merged + 2))
  printf 'trunk=%s\nlean=true\n%s' "$base" "$records" > "$MERGE_INFO_OUT"
  echo "landing train: ${merged} of ${#cars[@]} member(s) merged onto ${trunk} ${base:0:12}"
  cat "$PLAN_OUT"
}

main "$@"
exit 0
