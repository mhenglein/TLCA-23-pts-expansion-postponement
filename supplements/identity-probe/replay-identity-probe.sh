#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../formal"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
shared=../supplements/identity-edge
src=../supplements/identity-probe
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake env lean --version
lake build FrontierResearch.UpperCallFinal FrontierResearch.ClosedReturnIdentity FrontierResearch.PredicateHeadFree
export LEAN_PATH="$tmp"
for name in EdgeBasic EdgePass EdgeCycle EdgeSolo EdgeExact EdgeBind EdgeBridge; do
  lake env lean -R "$shared" -o "$tmp/$name.olean" "$shared/$name.lean"
done
for name in ProbeData ProbeShape ProbePositive ProbeAlign ProbeSteps ProbePeel ProbeLoss ProbeFinal ProbeAudit; do
  lake env lean -R "$src" -o "$tmp/$name.olean" "$src/$name.lean"
done
lake env leanchecker --fresh -v ProbeFinal
