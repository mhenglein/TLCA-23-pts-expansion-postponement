#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../formal"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
src=../supplements/persistent-sorting
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake env lean --version
lake build FrontierResearch.Certify FrontierResearch.ClosedIdentityControl \
  FrontierResearch.LambdaInputCriterion FrontierResearch.ClosedReturnFixed \
  FrontierResearch.SameSubjectControl
lake env lean -R "$src" -o "$tmp/PersistentSorting.olean" "$src/PersistentSorting.lean"
LEAN_PATH="$tmp" lake env lean "$src/Audit.lean"
LEAN_PATH="$tmp" lake env leanchecker --fresh -v PersistentSorting
