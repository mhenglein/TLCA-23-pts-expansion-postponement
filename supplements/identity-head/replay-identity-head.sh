#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../formal"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
shared=../supplements/closed-world
src=../supplements/identity-head
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake env lean --version
lake build FrontierResearch.UpperCallFinal FrontierResearch.ClosedReturnIdentity FrontierResearch.ActualIdentityPlug FrontierResearch.PredicateHeadSplit FrontierResearch.PredicateHeadFree
export LEAN_PATH="$tmp"
for name in WorldContext WorldAppend WorldProduct WorldSingle WorldSort WorldTests WorldBinder WorldSeal WorldCall WorldPath WorldObserve WorldPromotion WorldEnv WorldFundamental WorldCriterion WorldPoint WorldGraph WorldWitness; do
  lake env lean -R "$shared" -o "$tmp/$name.olean" "$shared/$name.lean"
done
for name in IHeadGeneric IHeadLower IHeadLift IHeadOriginal IHeadExact IHeadStop IHeadCases IHeadDiverge IHeadFinal HeadAudit; do
  lake env lean -R "$src" -o "$tmp/$name.olean" "$src/$name.lean"
done
lake env leanchecker --fresh -v IHeadFinal
