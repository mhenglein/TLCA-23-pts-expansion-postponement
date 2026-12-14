#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../formal"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
src=../supplements/persistent-sorting
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake env lean --version
lake build FrontierResearch.LambdaInputCriterion FrontierResearch.NormalDomain FrontierResearch.Erasing FrontierResearch.HeadFrame
export LEAN_PATH="$tmp"
lake env lean -R ../supplements -o "$tmp/CloudPilot23.olean" ../supplements/CloudPilot23.lean
for name in CofinalSort CofinalSortExample CofinalSortTest CofinalSortOrder; do
  lake env lean -R "$src" -o "$tmp/$name.olean" "$src/$name.lean"
done
lake env lean -o "$tmp/CofinalSortAudit.olean" -R "$src" "$src/CofinalSortAudit.lean"
lake env leanchecker --fresh -v CofinalSortExample
lake env leanchecker --fresh -v CofinalSortOrder
