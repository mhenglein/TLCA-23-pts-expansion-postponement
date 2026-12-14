#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../formal"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
shared=../supplements/persistent-sorting
src=../supplements/sole-redex
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake env lean --version
lake build FrontierResearch.ActualIdentityFinal FrontierResearch.TwoActualIterate \
  FrontierResearch.NormalPairTest FrontierResearch.LambdaInputCriterion
export LEAN_PATH="$tmp"
for name in FixedRegularity FixedRegularityFixed ShortContext ShortContextPack; do
  lake env lean -R "$shared" -o "$tmp/$name.olean" "$shared/$name.lean"
done
for name in SoleRedex SoleRedexFixed SoleRedexIdentity SoleRedexSorted SoleRedexReturn; do
  lake env lean -R "$src" -o "$tmp/$name.olean" "$src/$name.lean"
done
lake env lean -R "$src" -o "$tmp/SoleRedexAudit.olean" "$src/SoleRedexAudit.lean"
lake env leanchecker --fresh -v SoleRedexReturn
