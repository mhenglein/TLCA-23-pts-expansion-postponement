#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../formal"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
src=../supplements/closed-world
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake env lean --version
lake build FrontierResearch.UpperCallFinal FrontierResearch.ClosedReturnIdentity FrontierResearch.ActualIdentityPlug
export LEAN_PATH="$tmp"
for name in WorldContext WorldAppend WorldProduct WorldSingle WorldSort WorldTests WorldBinder WorldSeal WorldCall WorldPath WorldObserve WorldPromotion WorldEnv WorldFundamental WorldCriterion WorldPoint WorldGraph WorldWitness WorldAudit; do
  lake env lean -R "$src" -o "$tmp/$name.olean" "$src/$name.lean"
done
lake env leanchecker --fresh -v WorldWitness
