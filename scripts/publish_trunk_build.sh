#!/usr/bin/env bash
# Incrementally build the current `origin/<trunk>` in a dedicated detached builder worktree and
# atomically publish `<main-checkout>/.lake/trunk-cache` for worktrees to clone via
# `scripts/clone_trunk_build.sh` (adapted from `grothendieck-lean/scripts/master_build_job.sh`).
#
#   scripts/publish_trunk_build.sh [--no-fetch]
#
# Validates that any pre-existing `$JETS_BUILDER` is a dedicated, clean linked git worktree of
# `<main-checkout>` before building so dirty sources can never be stamped with a clean trunk SHA.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=scripts/agent_ids.sh
source "${SCRIPT_DIR}/agent_ids.sh"

NO_FETCH="no"
if [[ "${1:-}" == "--no-fetch" ]]; then
  NO_FETCH="yes"
  shift
fi
if [[ $# -ne 0 ]]; then
  echo "usage: $0 [--no-fetch]" >&2
  exit 2
fi

detect_main_checkout() {
  if [[ -n "${JETS_MAIN:-}" ]]; then
    (cd "$JETS_MAIN" && pwd -P)
    return
  fi
  local common
  common="$(git -C "$SCRIPT_DIR" rev-parse --path-format=absolute --git-common-dir)"
  (cd "$(dirname "$common")" && pwd -P)
}

clone_tree() {
  local src="$1" dst="$2"
  if [[ "$(uname)" == "Darwin" ]]; then
    cp -c -R "$src" "$dst" 2>/dev/null || cp -R "$src" "$dst"
  else
    cp --reflink=auto -R "$src" "$dst" 2>/dev/null || cp -R "$src" "$dst"
  fi
}

lean_relevant_changed() {
  local old_sha="$1" new_sha="$2"
  git -C "$MAIN" diff --name-only "${old_sha}..${new_sha}" |
    grep -qE '^(ArithmeticJets\.lean$|Achievements\.lean$|ArithmeticJets/|Achievements/|lakefile\.(toml|lean)$|lake-manifest\.json$|lean-toolchain$)'
}

validate_existing_builder() {
  local main_dir="$1" builder_dir="$2"
  if [[ -L "$builder_dir" || ! -d "$builder_dir" ]]; then
    echo "refusing: builder path ${builder_dir} is not a real directory" >&2
    exit 1
  fi
  local builder_real main_git builder_common
  builder_real="$(cd "$builder_dir" && pwd -P)"
  if [[ "$builder_real" == "$main_dir" || "$builder_real" == "${main_dir}/"* ]]; then
    echo "refusing: builder ${builder_real} aliases or lies inside main checkout ${main_dir}" >&2
    exit 1
  fi
  if [[ ! -f "${builder_real}/.git" ]]; then
    echo "refusing: existing builder ${builder_real} is not a linked git worktree (.git file missing)" >&2
    exit 1
  fi
  main_git="$(cd "${main_dir}/.git" && pwd -P)"
  builder_common="$(git -C "$builder_real" rev-parse --path-format=absolute --git-common-dir 2>/dev/null || true)"
  if [[ -z "$builder_common" || ! -d "$builder_common" || "$(cd "$builder_common" && pwd -P)" != "$main_git" ]]; then
    echo "refusing: existing builder ${builder_real} is not a worktree of ${main_dir}" >&2
    exit 1
  fi
  if [[ -n "$(git -C "$builder_real" symbolic-ref -q HEAD || true)" ]]; then
    echo "refusing: existing builder ${builder_real} has an attached branch; dedicated builder must be detached" >&2
    exit 1
  fi
  if [[ -L "${builder_real}/.lake" ]]; then
    echo "refusing: ${builder_real}/.lake is a symlink" >&2
    exit 1
  fi
  local dirty
  dirty="$(git -C "$builder_real" status --porcelain --untracked-files=all)"
  if [[ -n "$dirty" ]]; then
    echo "refusing: builder worktree ${builder_real} has uncommitted or untracked changes:" >&2
    printf '%s\n' "$dirty" >&2
    exit 1
  fi
}

MAIN="$(detect_main_checkout)"
BUILDER="${JETS_BUILDER:-$(dirname "$MAIN")/arithmetic-jets-trunk-build}"
mkdir -p "${MAIN}/.lake"
LOCK="${MAIN}/.lake/trunk-build.lock"

if [[ -z "${TRUNK_BUILD_LOCKED:-}" ]]; then
  TRUNK_BUILD_LOCKED=1 exec python3 -c '
import fcntl, subprocess, sys
with open(sys.argv[1], "w") as fh:
    fcntl.flock(fh, fcntl.LOCK_EX)
    sys.exit(subprocess.call(sys.argv[2:]))
' "$LOCK" bash "$0" ${NO_FETCH:+$([[ "$NO_FETCH" == "yes" ]] && echo "--no-fetch")}
fi

if [[ "$NO_FETCH" != "yes" ]]; then
  git -C "$MAIN" fetch -q origin
fi

TRUNK="$(detect_trunk_branch "$MAIN")"
TARGET_REF="origin/${TRUNK}"
if ! git -C "$MAIN" rev-parse --verify -q "${TARGET_REF}^{commit}" >/dev/null; then
  TARGET_REF="$TRUNK"
fi
TARGET="$(git -C "$MAIN" rev-parse "${TARGET_REF}")"
CACHE_DIR="${MAIN}/.lake/trunk-cache"
BUILT="$(cat "${CACHE_DIR}/built-commit" 2>/dev/null || true)"

if [[ "$BUILT" == "$TARGET" && -d "$CACHE_DIR" ]]; then
  echo "trunk build cache already current for ${TRUNK} @ ${TARGET:0:12}"
  exit 0
fi

# Validate any pre-existing builder even before fast-forwarding `built-commit`, so a corrupted or
# dirty builder is flagged immediately.
if [[ -e "$BUILDER" || -L "$BUILDER" ]]; then
  validate_existing_builder "$MAIN" "$BUILDER"
fi

if [[ -n "$BUILT" && -d "$CACHE_DIR" ]] \
   && git -C "$MAIN" cat-file -e "${BUILT}^{commit}" 2>/dev/null \
   && ! lean_relevant_changed "$BUILT" "$TARGET"; then
  printf '%s\n' "$TARGET" > "${CACHE_DIR}/built-commit.new"
  mv "${CACHE_DIR}/built-commit.new" "${CACHE_DIR}/built-commit"
  if [[ -d "${BUILDER}/.lake/build" ]]; then
    printf '%s\n' "$TARGET" > "${BUILDER}/.lake/build/built-commit"
  fi
  echo "no Lean-relevant changes since ${BUILT:0:12}: advanced trunk-cache to ${TARGET:0:12}"
  exit 0
fi

if [[ ! -e "$BUILDER" ]]; then
  python3 - "$MAIN" "$BUILDER" <<'PY'
from pathlib import Path
import sys

main = Path(sys.argv[1]).resolve()
builder_parent = Path(sys.argv[2]).expanduser().parent.resolve()
cand = builder_parent / Path(sys.argv[2]).name
if cand == main or main in cand.parents:
    sys.exit(f"refusing: builder path {cand} aliases or lies inside {main}")
PY
  git -C "$MAIN" worktree add --detach "$BUILDER" "$TARGET"
  mkdir -p "${BUILDER}/.lake"
  if [[ -d "$CACHE_DIR" ]]; then
    clone_tree "$CACHE_DIR" "${BUILDER}/.lake/build"
  elif [[ -d "${MAIN}/.lake/build" ]]; then
    clone_tree "${MAIN}/.lake/build" "${BUILDER}/.lake/build"
  fi
fi

validate_existing_builder "$MAIN" "$BUILDER"
cd "$BUILDER"
git checkout -q --detach "$TARGET"

if [[ -f "${SCRIPT_DIR}/package_store.sh" ]]; then
  bash "${SCRIPT_DIR}/package_store.sh" --if-needed
elif [[ -e "${MAIN}/.lake/packages" && ! -e .lake/packages ]]; then
  ln -s "${MAIN}/.lake/packages" .lake/packages
fi

rm -f .lake/build/built-commit
echo "building ${TRUNK} @ ${TARGET:0:12} in ${BUILDER}..."
LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}" lake build --wfail
printf '%s\n' "$TARGET" > .lake/build/built-commit

rm -rf "${CACHE_DIR}.new"
clone_tree .lake/build "${CACHE_DIR}.new"
if [[ -d "$CACHE_DIR" ]]; then
  rm -rf "${CACHE_DIR}.old"
  mv "$CACHE_DIR" "${CACHE_DIR}.old"
fi
mv "${CACHE_DIR}.new" "$CACHE_DIR"
rm -rf "${CACHE_DIR}.old"
echo "published ${CACHE_DIR} for ${TRUNK} @ ${TARGET:0:12}"
