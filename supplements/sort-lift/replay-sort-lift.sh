#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../formal"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
src=../supplements/sort-lift
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake env lean --version
lake build FrontierResearch.LambdaInputCriterion FrontierResearch.SortPaths FrontierResearch.ContextForce FrontierResearch.Barrier FrontierResearch.PairedSort FrontierResearch.SortTransfer FrontierResearch.HeadFrame FrontierResearch.Certify FrontierResearch.ClosedIdentityControl FrontierResearch.ClosedReturnFixed FrontierResearch.SameSubjectControl FrontierResearch.PairWitness.Stages FrontierResearch.NormalTelescope FrontierResearch.ProductHead
export LEAN_PATH="$tmp"
shared=../supplements/persistent-sorting
lake env lean -R ../supplements -o "$tmp/CloudPilot23.olean" ../supplements/CloudPilot23.lean
lake env lean -R ../supplements/sort-recovery -o "$tmp/Recovery.olean" ../supplements/sort-recovery/Recovery.lean
for name in CofinalSort PersistentSorting LoopCofinal LoopSorts LoopBody; do
  lake env lean -R "$shared" -o "$tmp/$name.olean" "$shared/$name.lean"
done
for name in LiftCofinal LiftProduct LiftEdge LiftFormation LiftCompare LiftCycle LiftTransfer LiftTable LiftControl LiftAudit; do
  lake env lean -R "$src" -o "$tmp/$name.olean" "$src/$name.lean"
done
lake env leanchecker --fresh -v LiftControl
