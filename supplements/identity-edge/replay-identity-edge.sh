#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../formal"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
src=../supplements/identity-edge
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake env lean --version
lake build FrontierResearch.FirstGap FrontierResearch.ClosedReturnIdentity
export LEAN_PATH="$tmp"
for name in EdgeBasic EdgePass EdgeCycle EdgeSolo EdgeExact EdgeBind EdgeBridge EdgeExpand EdgeList EdgeObserve EdgeLower EdgeEnv EdgeFundamental EdgeCriterion EdgeLength EdgeIntro EdgeFinal EdgeAudit; do
  lake env lean -R "$src" -o "$tmp/$name.olean" "$src/$name.lean"
done
lake env leanchecker --fresh -v EdgeFinal
