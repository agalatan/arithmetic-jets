#!/usr/bin/env bash
# Seed a git worktree (or isolated build directory) with the manifest-keyed `.lake/packages` store
# and a copy-on-write / reflink clone of the published trunk `.lake/trunk-cache` snapshot so Lake
# recompiles only what the branch changed (adapted from `grothendieck-lean/scripts/clone_master_build.sh`).
#
#   scripts/clone_trunk_build.sh <worktree>            # worktree without `.lake/build` yet
#   scripts/clone_trunk_build.sh --replace <worktree>  # replace an existing `.lake/build`

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

REPLACE="no"
if [[ "${1:-}" == "--replace" ]]; then
  REPLACE="yes"
  shift
fi
if [[ $# -ne 1 ]]; then
  echo "usage: $0 [--replace] <worktree>" >&2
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

MAIN="$(detect_main_checkout)"
WT="$(cd "$1" && pwd -P)"

if [[ "$WT" == "$MAIN" ]]; then
  echo "refusing: ${WT} is the main checkout" >&2
  exit 1
fi

if [[ -d "${MAIN}/.lake/trunk-cache" && -f "${MAIN}/.lake/trunk-cache/built-commit" ]]; then
  SRC="${MAIN}/.lake/trunk-cache"
elif [[ -d "${MAIN}/.lake/build" ]]; then
  SRC="${MAIN}/.lake/build"
else
  echo "no published trunk cache found (${MAIN}/.lake/trunk-cache); run scripts/publish_trunk_build.sh first" >&2
  exit 1
fi

mkdir -p "${WT}/.lake"
if [[ -f "${WT}/lake-manifest.json" && "${SKIP_PACKAGE_STORE:-0}" != "1" ]]; then
  if [[ -f "${SCRIPT_DIR}/package_store.sh" && ( -d "${MAIN}/.lake/packages" || -n "${PACKAGE_STORE_ROOT:-}" ) ]]; then
    if [[ -d "${MAIN}/.lake/packages" && ! -L "${MAIN}/.lake/packages" && -z "${PACKAGE_STORE_ROOT:-}" ]]; then
      ln -sfn "${MAIN}/.lake/packages" "${WT}/.lake/packages"
    else
      (cd "$WT" && bash "${SCRIPT_DIR}/package_store.sh" --if-needed)
    fi
  fi
fi

if [[ -e "${WT}/.lake/build" ]]; then
  if [[ "$REPLACE" == "yes" ]]; then
    rm -rf "${WT}/.lake/build"
  else
    echo "refusing: ${WT}/.lake/build already exists (pass --replace to refresh)" >&2
    exit 1
  fi
fi

clone_tree "$SRC" "${WT}/.lake/build"
BUILT="$(cat "${SRC}/built-commit" 2>/dev/null || echo "unrecorded")"
echo "cloned trunk build (${BUILT:0:12}) into ${WT}/.lake/build"

if [[ "$BUILT" != "unrecorded" ]] && git -C "$WT" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
  BASE="$(git -C "$WT" merge-base HEAD "$BUILT" 2>/dev/null || true)"
  if [[ "$BASE" != "$BUILT" ]]; then
    echo "note: branch HEAD does not contain ${BUILT:0:12}; Lake will incrementally rebuild differing modules"
  fi
fi
