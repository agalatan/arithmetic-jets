#!/usr/bin/env bash
# Give the current checkout a manifest-keyed shared `.lake/packages` store so worktrees and
# isolated build directories share one read-consistent Mathlib package tree per `lake-manifest.json`
# (adapted from `grothendieck-lean/scripts/package_store.sh`).
#
#   scripts/package_store.sh --check-pins [CHECKOUT]        (read-only pin check)
#   scripts/package_store.sh [--if-needed] [STORE_ROOT]     (or STORE_ROOT from $PACKAGE_STORE_ROOT)
#
# Each manifest gets its own directory `<STORE_ROOT>/packages-<first-16-hex-of-sha256(lake-manifest.json)>`,
# locked exclusively via `fcntl.flock` during setup. Existing non-symlink `.lake/packages` directories
# are left untouched so running builds are never disturbed.

set -euo pipefail

check_pins() {
  python3 - "$1" "${2:-.}" <<'PINS'
import json
from pathlib import Path
import subprocess
import sys

mode, root = sys.argv[1], Path(sys.argv[2])
manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
for pin in manifest.get("packages", []):
    if pin.get("type", "git") != "git":
        continue
    name, want = pin["name"], pin["rev"]
    checkout = root / ".lake/packages" / name
    if mode == "existing" and not checkout.exists() and not checkout.is_symlink():
        continue
    have = "missing"
    if checkout.exists() or checkout.is_symlink():
        have = "not a Git checkout"
        if (checkout / ".git").exists():
            res = subprocess.run(
                ["git", "-C", str(checkout), "rev-parse", "--verify", "HEAD"],
                capture_output=True,
                text=True,
            )
            if res.returncode == 0:
                have = res.stdout.strip()
    if have != want:
        sys.exit(f"package store: {name} is {have}, manifest pins {want}")
PINS
}

if [[ "${1:-}" == "--check-pins" ]]; then
  check_pins all "${2:-.}"
  exit 0
fi

if_needed="no"
if [[ "${1:-}" == "--if-needed" ]]; then
  if_needed="yes"
  shift
fi

default_store_root() {
  local common main_dir
  common="$(git rev-parse --path-format=absolute --git-common-dir 2>/dev/null || true)"
  if [[ -n "$common" && -d "$common" ]]; then
    main_dir="$(cd "$(dirname "$common")" && pwd -P)"
    printf '%s/arithmetic-jets-packages\n' "$(dirname "$main_dir")"
  else
    printf '%s/arithmetic-jets-packages\n' "$(cd .. && pwd -P)"
  fi
}

if [[ $# -ge 1 ]]; then
  root="$1"
elif [[ -n "${PACKAGE_STORE_ROOT:-}" ]]; then
  root="$PACKAGE_STORE_ROOT"
else
  root="$(default_store_root)"
fi

sha256_file() {
  { sha256sum "$1" 2>/dev/null || shasum -a 256 "$1"; } | awk '{print $1}'
}

full="$(sha256_file lake-manifest.json)"
key="${full:0:16}"

if [[ "$if_needed" == "yes" && -e .lake/packages ]] \
   && { [[ ! -f .lake/packages/.manifest-sha256 ]] || [[ "$(cat .lake/packages/.manifest-sha256)" == "$full" ]]; } \
   && check_pins all 2>/dev/null; then
  echo "package store: packages already match manifest ${key}; nothing to do"
  exit 0
fi

store="${root}/packages-${key}"
mkdir -p .lake
if [[ -L .lake/packages || ! -e .lake/packages ]]; then
  mkdir -p "$root"
  lock="${store}.lock"
else
  lock=".lake/packages.lock"
fi

if [[ -z "${PACKAGE_STORE_LOCKED:-}" ]]; then
  PACKAGE_STORE_LOCKED=1 exec python3 -c '
import fcntl, subprocess, sys
with open(sys.argv[1], "w") as fh:
    fcntl.flock(fh, fcntl.LOCK_EX)
    sys.exit(subprocess.call(sys.argv[2:]))
' "$lock" bash "$0" "$root"
fi

linked="no"
if [[ -L .lake/packages || ! -e .lake/packages ]]; then
  mkdir -p "$store"
  ln -sfn "$store" .lake/packages
  linked="yes"
  echo "package store: .lake/packages -> ${store} (manifest key ${key})"
else
  echo "package store: .lake/packages is a private directory; keeping in place"
fi

if [[ "$linked" == "yes" ]]; then
  if [[ -f "${store}/.manifest-sha256" ]]; then
    [[ "$(cat "${store}/.manifest-sha256")" == "$full" ]] || {
      echo "package store: ${store} belongs to a different manifest; refusing" >&2
      exit 1
    }
  else
    printf '%s\n' "$full" > "${store}/.manifest-sha256"
  fi
fi

toolchain="$(tr -d '[:space:]' < lean-toolchain 2>/dev/null || echo none)"
stamp="${full} ${toolchain}"
cached="$(cat .lake/packages/.cache-stamp 2>/dev/null || true)"
olean=".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean"

if [[ "$linked" == "yes" ]] || { [[ "$cached" == "$stamp" && -f "$olean" ]]; }; then
  check_pins existing || {
    echo "package store: pinned dependency revision mismatch; refusing" >&2
    exit 1
  }
fi

if [[ "$cached" != "$stamp" || ! -f "$olean" ]] || ! check_pins all 2>/dev/null; then
  echo "package store: fetching precompiled Mathlib cache for manifest ${key} (${toolchain})"
  rm -f .lake/packages/.cache-stamp
  lake exe cache get
  check_pins all
  printf '%s\n' "$stamp" > .lake/packages/.cache-stamp
fi
