#!/usr/bin/env bash
# Classify a refused `git push` of a checked landing when trunk itself did not move.
# Usage: scripts/land_push_refusal.sh <base-sha> <merge-candidate-ref> <push-stderr-file>
# Prints one of:
#   workflow-permission   delivery modifies `.github/workflows` and token lacks `workflows` write scope
#   workflow-unexplained  delivery modifies `.github/workflows`, but push failed for another reason
#   other                 delivery does not modify `.github/workflows`

set -uo pipefail

base="$1"
candidate="$2"
errfile="$3"

git diff --quiet "$base" "$candidate" -- .github/workflows
case $? in
  0)
    echo "other"
    exit 0
    ;;
  1) ;;
  *)
    echo "land_push_refusal: git diff failed" >&2
    exit 2
    ;;
esac

if grep -qiE "without .?workflows.? permission|refusing to allow .* to (create or update|update) workflow" "$errfile"; then
  echo "workflow-permission"
else
  echo "workflow-unexplained"
fi
