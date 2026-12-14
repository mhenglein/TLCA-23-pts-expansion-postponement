#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../formal"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
shared=../supplements/persistent-sorting
neutral=../supplements/neutral-reflection
heads=../supplements/head-delivery
src=../supplements/binder-capture
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake env lean --version
lake build FrontierResearch.NormalLossFinal FrontierResearch.PrincipalSupplySpine \
  FrontierResearch.LoopTest FrontierResearch.LambdaInputCriterion FrontierResearch.VisibleArgument \
  FrontierResearch.HeadFrame FrontierResearch.NormalPairTest FrontierResearch.ActualIdentityFinal \
  FrontierResearch.PredicateBinderFinal FrontierResearch.Certify FrontierResearch.ClosedIdentityControl \
  FrontierResearch.ClosedReturnFixed FrontierResearch.SameSubjectControl
export LEAN_PATH="$tmp"
for name in FixedRegularity FixedRegularityFixed ShortContext PersistentSorting; do
  lake env lean -R "$shared" -o "$tmp/$name.olean" "$shared/$name.lean"
done
for name in NeutralReflect NeutralCover NeutralExtend NeutralSupply NeutralApplication \
    NeutralLoss NeutralLoop NeutralBoundary NeutralFinal; do
  lake env lean -R "$neutral" -o "$tmp/$name.olean" "$neutral/$name.lean"
done
for name in HeadCast HeadValue HeadBind HeadApply HeadProgram HeadTree HeadGenerate \
    HeadFlatten HeadSubstitution HeadClosure HeadPredicate HeadLoss HeadControl HeadFinal; do
  lake env lean -R "$heads" -o "$tmp/$name.olean" "$heads/$name.lean"
done
for name in CaptureRaw CaptureMark CaptureAvoid CaptureOpaque CaptureSeed CaptureWitness \
    CaptureCompare CaptureLimit CaptureOpen CaptureStrict CaptureFrame CaptureTrim \
    CaptureBarrier CaptureShell CapturePair CaptureFinal; do
  lake env lean -R "$src" -o "$tmp/$name.olean" "$src/$name.lean"
done
lake env lean -R "$src" -o "$tmp/CaptureAudit.olean" "$src/CaptureAudit.lean"
lake env leanchecker --fresh -v CaptureFinal
