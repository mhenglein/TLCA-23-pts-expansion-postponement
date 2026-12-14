import Lean
import IHeadOriginal

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`WorldContext, `WorldAppend, `WorldProduct, `WorldSingle, `WorldSort, `WorldTests, `WorldBinder, `WorldSeal, `WorldCall, `WorldPath, `WorldObserve, `WorldPromotion, `WorldEnv, `WorldFundamental, `WorldCriterion, `WorldPoint, `WorldGraph, `WorldWitness, `IHeadGeneric, `IHeadLower, `IHeadLift, `IHeadOriginal] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms FrontierResearch.IdentityHead.plug
#print axioms FrontierResearch.IdentityHead.genericType
#print axioms FrontierResearch.IdentityHead.varNotSort
#print axioms FrontierResearch.IdentityHead.varNotPi
#print axioms FrontierResearch.IdentityHead.noHead
#print axioms FrontierResearch.IdentityHead.prefixType
#print axioms FrontierResearch.IdentityHead.onlySecond
#print axioms FrontierResearch.IdentityHead.Returns.apply
#print axioms FrontierResearch.IdentityHead.returnsOfDemand
#print axioms FrontierResearch.IdentityHead.ofProduct
#print axioms FrontierResearch.IdentityHead.closedRen
#print axioms FrontierResearch.IdentityHead.strengthen
#print axioms FrontierResearch.IdentityHead.closedResponse
#print axioms FrontierResearch.IdentityHead.test
#print axioms FrontierResearch.IdentityHead.enough
#print axioms FrontierResearch.IdentityHead.product
#print axioms FrontierResearch.IdentityHead.universal
#print axioms FrontierResearch.IdentityHead.single
#print axioms FrontierResearch.IdentityHead.preserveLeft
#print axioms FrontierResearch.IdentityHead.preserveRight
#print axioms FrontierResearch.IdentityHead.dropOne
#print axioms FrontierResearch.IdentityHead.dropLeft
#print axioms FrontierResearch.IdentityHead.arrow
#print axioms FrontierResearch.IdentityHead.originalCall
#print axioms FrontierResearch.IdentityHead.originalEnough
#print axioms FrontierResearch.IdentityHead.original
#print axioms FrontierResearch.IdentityHead.universalOriginal
#print axioms FrontierResearch.IdentityHead.starOriginal
