#!/usr/bin/env bash
# Incrementally build the current `origin/<trunk>` in a dedicated detached builder worktree and
# atomically publish `<main-checkout>/.lake/trunk-cache` for worktrees to clone via
# `scripts/clone_trunk_build.sh` (adapted from `grothendieck-lean/scripts/master_build_job.sh`).
#
#   scripts/publish_trunk_build.sh [--no-fetch]
#
# Uses copy-on-write (`cp -c -R` on macOS APFS, `cp --reflink=auto -R` on Linux when supported)
# and skips invoking Lake when no Lean-relevant files changed since the last published snapshot.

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

if [[ ! -d "$BUILDER" ]]; then
  git -C "$MAIN" worktree add --detach "$BUILDER" "$TARGET"
  mkdir -p "${BUILDER}/.lake"
  if [[ -d "$CACHE_DIR" ]]; then
    clone_tree "$CACHE_DIR" "${BUILDER}/.lake/build"
  elif [[ -d "${MAIN}/.lake/build" ]]; then
    clone_tree "${MAIN}/.lake/build" "${BUILDER}/.lake/build"
  fi
fi

cd "$BUILDER"
git checkout -q --detach "$TARGET"

if [[ "${SKIP_PACKAGE_STORE:-0}" != "1" ]]; then
  if [[ -f "${SCRIPT_DIR}/package_store.sh" ]]; then
    bash "${SCRIPT_DIR}/package_store.sh" --if-needed
  elif [[ -e "${MAIN}/.lake/packages" && ! -e .lake/packages ]]; then
    ln -s "${MAIN}/.lake/packages" .lake/packages
  fi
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
