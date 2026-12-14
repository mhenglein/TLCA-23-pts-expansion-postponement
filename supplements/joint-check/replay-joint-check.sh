#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../formal"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
src=../supplements/joint-check
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake env lean --version
lake build FrontierResearch.Certify FrontierResearch.ClosedIdentityControl FrontierResearch.LambdaInputCriterion FrontierResearch.ClosedReturnFixed FrontierResearch.SameSubjectControl FrontierResearch.SortPaths FrontierResearch.ProductHead FrontierResearch.PairedSort FrontierResearch.SortTransfer FrontierResearch.HeadFrame FrontierResearch.ContextForce FrontierResearch.Barrier FrontierResearch.FirstGap FrontierResearch.ClosedReturnIdentity FrontierResearch.UpperCallFinal FrontierResearch.ActualIdentityPlug FrontierResearch.PredicateHeadFree FrontierResearch.PredicateHeadSplit FrontierResearch.PairWitness.Stages FrontierResearch.NormalTelescope
export LEAN_PATH="$tmp"
shared=../supplements/persistent-sorting
lake env lean -R ../supplements -o "$tmp/CloudPilot23.olean" ../supplements/CloudPilot23.lean
lake env lean -R ../supplements/sort-recovery -o "$tmp/Recovery.olean" ../supplements/sort-recovery/Recovery.lean
for name in CofinalSort PersistentSorting LoopCofinal LoopSorts LoopBody; do
  lake env lean -R "$shared" -o "$tmp/$name.olean" "$shared/$name.lean"
done
compile_group() {
  local dir="../supplements/$1"
  shift
  for name in "$@"; do
    lake env lean -R "$dir" -o "$tmp/$name.olean" "$dir/$name.lean"
  done
}
compile_group identity-edge EdgeBasic EdgePass EdgeCycle EdgeSolo EdgeExact EdgeBind EdgeBridge EdgeExpand EdgeList EdgeObserve EdgeLower EdgeEnv EdgeFundamental EdgeCriterion EdgeLength EdgeIntro EdgeFinal EdgeAudit
compile_group identity-probe ProbeData ProbeShape ProbePositive ProbeAlign ProbeSteps ProbePeel ProbeLoss ProbeFinal ProbeAudit
compile_group closed-world WorldContext WorldAppend WorldProduct WorldSingle WorldSort WorldTests WorldBinder WorldSeal WorldCall WorldPath WorldObserve WorldPromotion WorldEnv WorldFundamental WorldCriterion WorldPoint WorldGraph WorldWitness WorldAudit
compile_group identity-head IHeadGeneric IHeadLower IHeadLift IHeadOriginal IHeadExact IHeadStop IHeadCases IHeadDiverge IHeadFinal HeadAudit
compile_group sort-lift LiftCofinal LiftProduct LiftEdge LiftFormation LiftCompare LiftCycle LiftTransfer LiftTable LiftControl LiftAudit
compile_group sort-marker MarkerSystem MarkerCall MarkerRead MarkerExact MarkerCriterion MarkerShell MarkerOne MarkerCorners MarkerAudit
compile_group domain-lists DomainPaths DomainReplay DomainSite DomainLocate DomainSpine DomainPeak DomainDouble DomainTable ListsAudit
for name in JointTransfer JointCompare JointBoundary JointLambda JointCriterion JointAudit; do
  lake env lean -R "$src" -o "$tmp/$name.olean" "$src/$name.lean"
done
lake env leanchecker --fresh -v JointCriterion
