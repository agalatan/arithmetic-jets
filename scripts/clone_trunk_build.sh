#!/usr/bin/env bash
# Seed a git worktree (or isolated build directory) with a validated `.lake/packages` tree and a
# copy-on-write / reflink clone of the published trunk `.lake/trunk-cache` snapshot so Lake
# recompiles only what the branch changed (adapted from `grothendieck-lean/scripts/clone_master_build.sh`).
#
#   scripts/clone_trunk_build.sh <worktree>            # worktree without `.lake/build` yet
#   scripts/clone_trunk_build.sh --replace <worktree>  # replace an existing private `.lake/build`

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
if [[ ! -d "$1" ]]; then
  echo "refusing: target directory $1 does not exist" >&2
  exit 1
fi
WT="$(cd "$1" && pwd -P)"

# 1. Strict physical containment and symlink/alias validation BEFORE any filesystem mutation.
python3 - "$MAIN" "$WT" <<'PY'
from pathlib import Path
import sys

main = Path(sys.argv[1]).resolve()
wt = Path(sys.argv[2]).resolve()

if wt == main:
    sys.exit(f"refusing: {wt} is the main checkout")
if main in wt.parents:
    sys.exit(f"refusing: {wt} lies inside the main checkout {main}")

wt_lake = Path(sys.argv[2]) / ".lake"
if wt_lake.is_symlink():
    sys.exit(f"refusing: {wt_lake} is a symlink; worktree .lake must be a private directory")
if wt_lake.exists():
    lake_real = wt_lake.resolve()
    if lake_real != wt / ".lake" or lake_real == main / ".lake" or main in lake_real.parents:
        sys.exit(f"refusing: {wt_lake} resolves to {lake_real}, outside private worktree containment")

wt_build = wt_lake / "build"
if wt_build.is_symlink():
    sys.exit(f"refusing: {wt_build} is a symlink; refusing to follow or replace aliased build path")
if wt_build.exists():
    build_real = wt_build.resolve()
    if build_real != wt / ".lake" / "build" or main in build_real.parents:
        sys.exit(f"refusing: {wt_build} resolves to {build_real}, outside private worktree containment")
PY

if [[ -d "${MAIN}/.lake/trunk-cache" && -f "${MAIN}/.lake/trunk-cache/built-commit" ]]; then
  SRC="${MAIN}/.lake/trunk-cache"
elif [[ -d "${MAIN}/.lake/build" ]]; then
  SRC="${MAIN}/.lake/build"
else
  echo "no published trunk cache found (${MAIN}/.lake/trunk-cache); run scripts/publish_trunk_build.sh first" >&2
  exit 1
fi

# 2. Check existing `.lake/build` refusal BEFORE creating `.lake` or touching `.lake/packages`.
if [[ -e "${WT}/.lake/build" ]]; then
  if [[ "$REPLACE" != "yes" ]]; then
    echo "refusing: ${WT}/.lake/build already exists (pass --replace to refresh)" >&2
    exit 1
  fi
fi

# 3. Validate or provision `.lake/packages` safely (preserving private directories and checking pins).
if [[ -f "${WT}/lake-manifest.json" ]]; then
  if [[ -d "${WT}/.lake/packages" && ! -L "${WT}/.lake/packages" ]]; then
    # Preserve private `.lake/packages` directory untouched; validate its pins before cloning build.
    bash "${SCRIPT_DIR}/package_store.sh" --check-pins "$WT"
  elif [[ -n "${PACKAGE_STORE_ROOT:-}" ]]; then
    mkdir -p "${WT}/.lake"
    (cd "$WT" && bash "${SCRIPT_DIR}/package_store.sh" --if-needed)
  elif [[ -e "${MAIN}/.lake/packages" ]]; then
    if [[ ! -f "${MAIN}/lake-manifest.json" ]] || ! cmp -s "${WT}/lake-manifest.json" "${MAIN}/lake-manifest.json"; then
      echo "refusing: ${WT}/lake-manifest.json differs from ${MAIN}/lake-manifest.json; run scripts/package_store.sh instead" >&2
      exit 1
    fi
    if [[ ! -f "${WT}/lean-toolchain" || ! -f "${MAIN}/lean-toolchain" ]] || ! cmp -s "${WT}/lean-toolchain" "${MAIN}/lean-toolchain"; then
      echo "refusing: ${WT}/lean-toolchain differs from ${MAIN}/lean-toolchain; run scripts/package_store.sh instead" >&2
      exit 1
    fi
    bash "${SCRIPT_DIR}/package_store.sh" --check-pins "$MAIN"
    mkdir -p "${WT}/.lake"
    # Note: `${WT}/.lake/packages` is guaranteed here to be either absent or a symlink (never a real dir).
    rm -f "${WT}/.lake/packages"
    ln -s "${MAIN}/.lake/packages" "${WT}/.lake/packages"
  else
    # Validate empty-package manifests cleanly; fails if git packages are required but absent.
    bash "${SCRIPT_DIR}/package_store.sh" --check-pins "$WT"
  fi
fi

mkdir -p "${WT}/.lake"
if [[ -e "${WT}/.lake/build" ]]; then
  rm -rf "${WT}/.lake/build"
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
