#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../formal"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
src=../supplements/persistent-sorting
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake env lean --version
lake build FrontierResearch.PairWitness.Stages FrontierResearch.LambdaInputCriterion \
  FrontierResearch.NormalTelescope FrontierResearch.HeadFrame FrontierResearch.SupplyReturnCofinal
export LEAN_PATH="$tmp"
for name in LoopCofinal Unfold UnfoldSimple UnfoldStream; do
  lake env lean -R "$src" -o "$tmp/$name.olean" "$src/$name.lean"
done
lake env lean "$src/UnfoldAudit.lean"
lake env leanchecker --fresh -v UnfoldStream
