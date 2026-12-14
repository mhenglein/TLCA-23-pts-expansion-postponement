import Lean
import LiftControl

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`LiftCofinal, `LiftProduct, `LiftEdge, `LiftFormation, `LiftCompare, `LiftCycle, `LiftTransfer, `LiftTable, `LiftControl] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms FrontierResearch.SortLift.Often.red
#print axioms FrontierResearch.SortLift.Often.up
#print axioms FrontierResearch.SortLift.Often.pick
#print axioms FrontierResearch.SortLift.Stays.red
#print axioms FrontierResearch.SortLift.Stays.up
#print axioms FrontierResearch.SortLift.stable
#print axioms FrontierResearch.SortLift.finiteInputs
#print axioms FrontierResearch.SortLift.assemble
#print axioms FrontierResearch.SortLift.decompose
#print axioms FrontierResearch.SortLift.product
#print axioms FrontierResearch.SortLift.Loss.ne
#print axioms FrontierResearch.SortLift.Stays.joint
#print axioms FrontierResearch.SortLift.Loss.joint
#print axioms FrontierResearch.SortLift.Edge.weak
#print axioms FrontierResearch.SortLift.Via.prefix
#print axioms FrontierResearch.SortLift.Via.sub
#print axioms FrontierResearch.SortLift.same
#print axioms FrontierResearch.SortLift.literal
#print axioms FrontierResearch.SortLift.over
#print axioms FrontierResearch.SortLift.sides
#print axioms FrontierResearch.SortLift.formation
#print axioms FrontierResearch.SortLift.via
#print axioms FrontierResearch.SortLift.escape
#print axioms FrontierResearch.SortLift.Walk.trans
#print axioms FrontierResearch.SortLift.Walk.mono
#print axioms FrontierResearch.SortLift.Walk.endAt
#print axioms FrontierResearch.SortLift.Exit.finish
#print axioms FrontierResearch.SortLift.sink
#print axioms FrontierResearch.SortLift.palettePairs
#print axioms FrontierResearch.SortLift.cycleFrom
#print axioms FrontierResearch.SortLift.cycle
#print axioms FrontierResearch.SortLift.noLoss
#print axioms FrontierResearch.SortLift.uniqueRanked
#print axioms FrontierResearch.SortLift.transferFixed
#print axioms FrontierResearch.SortLift.transfer
#print axioms FrontierResearch.SortLift.conflictLoss
#print axioms FrontierResearch.SortLift.conflictCycle
#print axioms FrontierResearch.SortLift.remaining
#print axioms FrontierResearch.SortLift.twoFinite
#print axioms FrontierResearch.SortLift.twoUnique
#print axioms FrontierResearch.SortLift.twoNoConflict
#print axioms FrontierResearch.SortLift.twoJoint
#print axioms FrontierResearch.SortLift.twoUnstable
#print axioms FrontierResearch.SortLift.twoTwin
#print axioms FrontierResearch.SortLift.twoIncompatible
#print axioms FrontierResearch.SortLift.twoPossible
#print axioms FrontierResearch.SortLift.twoUnranked
#print axioms FrontierResearch.SortLift.twoLoop
#print axioms FrontierResearch.SortLift.controlDomain
#print axioms FrontierResearch.SortLift.controlBody
#print axioms FrontierResearch.SortLift.control
