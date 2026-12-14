#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../formal"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
src=../supplements/sort-marker
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake env lean --version
lake build FrontierResearch.Certify FrontierResearch.ClosedIdentityControl FrontierResearch.LambdaInputCriterion FrontierResearch.ClosedReturnFixed FrontierResearch.SameSubjectControl
export LEAN_PATH="$tmp"
shared=../supplements/persistent-sorting
lake env lean -R "$shared" -o "$tmp/PersistentSorting.olean" "$shared/PersistentSorting.lean"
for name in MarkerSystem MarkerCall MarkerRead MarkerExact MarkerCriterion MarkerShell MarkerOne MarkerCorners MarkerAudit; do
  lake env lean -R "$src" -o "$tmp/$name.olean" "$src/$name.lean"
done
lake env leanchecker --fresh -v MarkerCorners
