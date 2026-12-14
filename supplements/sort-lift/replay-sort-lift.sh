#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../formal"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
src=../supplements/sort-lift
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake env lean --version
lake build FrontierResearch.LambdaInputCriterion FrontierResearch.SortPaths FrontierResearch.ContextForce FrontierResearch.Barrier
export LEAN_PATH="$tmp"
for name in LiftCofinal LiftProduct LiftEdge LiftFormation LiftCompare LiftCycle LiftTransfer LiftAudit; do
  lake env lean -R "$src" -o "$tmp/$name.olean" "$src/$name.lean"
done
lake env leanchecker --fresh -v LiftTransfer
