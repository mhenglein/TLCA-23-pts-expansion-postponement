import Lean
import ProbeFinal

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`EdgeBasic, `EdgePass, `EdgeCycle, `EdgeSolo, `EdgeExact, `EdgeBind, `EdgeBridge, `ProbeData, `ProbeShape, `ProbePositive, `ProbeAlign, `ProbeSteps, `ProbePeel, `ProbeLoss, `ProbeFinal] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms FrontierResearch.IdentityProbe.source
#print axioms FrontierResearch.IdentityProbe.Input.bad
#print axioms FrontierResearch.IdentityProbe.Input.typed
#print axioms FrontierResearch.IdentityProbe.Input.ep
#print axioms FrontierResearch.IdentityProbe.direct
#print axioms FrontierResearch.IdentityProbe.unused
#print axioms FrontierResearch.IdentityProbe.once
#print axioms FrontierResearch.IdentityProbe.bodyStep
#print axioms FrontierResearch.IdentityProbe.bodyParts
#print axioms FrontierResearch.IdentityProbe.parts
#print axioms FrontierResearch.IdentityProbe.everyReduct
#print axioms FrontierResearch.IdentityProbe.zero
#print axioms FrontierResearch.IdentityProbe.positive
#print axioms FrontierResearch.IdentityProbe.further
#print axioms FrontierResearch.IdentityProbe.downGood
#print axioms FrontierResearch.IdentityProbe.align
#print axioms FrontierResearch.IdentityProbe.restore
#print axioms FrontierResearch.IdentityProbe.Input.stages
#print axioms FrontierResearch.IdentityProbe.Stage.move
#print axioms FrontierResearch.IdentityProbe.Early.recover
#print axioms FrontierResearch.IdentityProbe.tagStep
#print axioms FrontierResearch.IdentityProbe.peelType
#print axioms FrontierResearch.IdentityProbe.peelFunction
#print axioms FrontierResearch.IdentityProbe.peelActual
#print axioms FrontierResearch.IdentityProbe.toCall
#print axioms FrontierResearch.IdentityProbe.split
#print axioms FrontierResearch.IdentityProbe.after
#print axioms FrontierResearch.IdentityProbe.lossIff
#print axioms FrontierResearch.IdentityProbe.Input.later
#print axioms FrontierResearch.IdentityProbe.exactInput
#print axioms FrontierResearch.IdentityProbe.persistent
#print axioms FrontierResearch.IdentityProbe.failure
#print axioms FrontierResearch.IdentityProbe.graph
#print axioms FrontierResearch.IdentityProbe.universal
#print axioms FrontierResearch.IdentityProbe.single
