import Lean
import NeutralFinal

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`FixedRegularity, `FixedRegularityFixed, `ShortContext, `NeutralReflect, `NeutralCover, `NeutralExtend, `NeutralSupply, `NeutralApplication, `NeutralLoss, `NeutralLoop, `NeutralBoundary, `NeutralFinal] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms FrontierResearch.NeutralReflect.Insert.same
#print axioms FrontierResearch.NeutralReflect.Insert.tail
#print axioms FrontierResearch.NeutralReflect.shifted
#print axioms FrontierResearch.NeutralReflect.Insert.extend
#print axioms FrontierResearch.NeutralReflect.Insert.move
#print axioms FrontierResearch.NeutralReflect.Decoder.underBinder
#print axioms FrontierResearch.NeutralReflect.Decoder.undo
#print axioms FrontierResearch.NeutralReflect.Decoder.reflect
#print axioms FrontierResearch.NeutralReflect.Decoder.sort
#print axioms FrontierResearch.NeutralReflect.Decoder.pi
#print axioms FrontierResearch.NeutralReflect.pull
#print axioms FrontierResearch.NeutralReflect.Map.extend
#print axioms FrontierResearch.NeutralReflect.Map.variable
#print axioms FrontierResearch.NeutralReflect.reconstruct
#print axioms FrontierResearch.NeutralReflect.reflect
#print axioms FrontierResearch.NeutralReflect.reflectSort
#print axioms FrontierResearch.NeutralReflect.reflectCone
#print axioms FrontierResearch.NeutralReflect.reflectCofinal
#print axioms FrontierResearch.NeutralReflect.Map.same
#print axioms FrontierResearch.NeutralReflect.Map.answer
#print axioms FrontierResearch.NeutralReflect.basic
#print axioms FrontierResearch.NeutralReflect.empty
#print axioms FrontierResearch.NeutralReflect.Covered.answer
#print axioms FrontierResearch.NeutralReflect.Covered.exact
#print axioms FrontierResearch.NeutralReflect.Covered.persistent
#print axioms FrontierResearch.NeutralReflect.Covered.principal
#print axioms FrontierResearch.NeutralReflect.Covered.through
#print axioms FrontierResearch.NeutralReflect.older
#print axioms FrontierResearch.NeutralReflect.eraseHead
#print axioms FrontierResearch.NeutralReflect.extendDecoder
#print axioms FrontierResearch.NeutralReflect.greatest
#print axioms FrontierResearch.NeutralReflect.spineSub
#print axioms FrontierResearch.NeutralReflect.pushMap
#print axioms FrontierResearch.NeutralReflect.weakCons
#print axioms FrontierResearch.NeutralReflect.Covered.add
#print axioms FrontierResearch.NeutralReflect.generatedWN
#print axioms FrontierResearch.NeutralReflect.Built.covered
#print axioms FrontierResearch.NeutralReflect.weakBuilt
#print axioms FrontierResearch.NeutralReflect.generatedCall
#print axioms FrontierResearch.NeutralReflect.Generated.before
#print axioms FrontierResearch.NeutralReflect.feedSpine
#print axioms FrontierResearch.NeutralReflect.first
#print axioms FrontierResearch.NeutralReflect.instanceGenerated
#print axioms FrontierResearch.NeutralReflect.Generated.sort
#print axioms FrontierResearch.NeutralReflect.Covered.specializes
#print axioms FrontierResearch.NeutralReflect.Generated.follow
#print axioms FrontierResearch.NeutralReflect.fixedSeven
#print axioms FrontierResearch.NeutralReflect.fixedFive
#print axioms FrontierResearch.NeutralReflect.more
#print axioms FrontierResearch.NeutralReflect.boxType
#print axioms FrontierResearch.NeutralReflect.force
#print axioms FrontierResearch.NeutralReflect.forceApp
#print axioms FrontierResearch.NeutralReflect.pair
#print axioms FrontierResearch.NeutralReflect.parts
#print axioms FrontierResearch.NeutralReflect.shallow
#print axioms FrontierResearch.NeutralReflect.reached
#print axioms FrontierResearch.NeutralReflect.Built.add
#print axioms FrontierResearch.NeutralReflect.advanceProd
#print axioms FrontierResearch.NeutralReflect.recoverRow
#print axioms FrontierResearch.NeutralReflect.rowOf
#print axioms FrontierResearch.NeutralReflect.suffix
#print axioms FrontierResearch.NeutralReflect.Hard.later
#print axioms FrontierResearch.NeutralReflect.Hard.divergent
#print axioms FrontierResearch.NeutralReflect.Hard.fixed
#print axioms FrontierResearch.NeutralReflect.Control.normalSound
#print axioms FrontierResearch.NeutralReflect.Control.develops
#print axioms FrontierResearch.NeutralReflect.Control.parts
#print axioms FrontierResearch.NeutralReflect.Control.checked
#print axioms FrontierResearch.NeutralReflect.Control.fromParts
#print axioms FrontierResearch.NeutralReflect.Control.generated
#print axioms FrontierResearch.NeutralReflect.Control.impossible
#print axioms FrontierResearch.NeutralReflect.Control.noForm
#print axioms FrontierResearch.NeutralReflect.Control.roots
#print axioms FrontierResearch.NeutralReflect.Control.shallowSeed
#print axioms FrontierResearch.NeutralReflect.Control.strictRoot
#print axioms FrontierResearch.NeutralReflect.Control.strict
#print axioms FrontierResearch.NeutralReflect.impossible
#print axioms FrontierResearch.NeutralReflect.domains
#print axioms FrontierResearch.NeutralReflect.returns
#print axioms FrontierResearch.NeutralReflect.products
#print axioms FrontierResearch.NeutralReflect.failureD
#print axioms FrontierResearch.NeutralReflect.outside
#print axioms FrontierResearch.NeutralReflect.blocked
#print axioms FrontierResearch.NeutralReflect.lostOutside
#print axioms FrontierResearch.NeutralReflect.after
#print axioms FrontierResearch.NeutralReflect.boundary
#print axioms FrontierResearch.NeutralReflect.rejects
#print axioms FrontierResearch.NeutralReflect.universal
#print axioms FrontierResearch.NeutralReflect.single
#print axioms FrontierResearch.NeutralReflect.treeMatch
#print axioms FrontierResearch.NeutralReflect.treeExact
#print axioms FrontierResearch.NeutralReflect.buildNear
#print axioms FrontierResearch.NeutralReflect.onBuilt
#print axioms FrontierResearch.NeutralReflect.onNear
#print axioms FrontierResearch.NeutralReflect.onOpen
