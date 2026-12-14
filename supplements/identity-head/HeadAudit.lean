import Lean
import IHeadFinal

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`WorldContext, `WorldAppend, `WorldProduct, `WorldSingle, `WorldSort, `WorldTests, `WorldBinder, `WorldSeal, `WorldCall, `WorldPath, `WorldObserve, `WorldPromotion, `WorldEnv, `WorldFundamental, `WorldCriterion, `WorldPoint, `WorldGraph, `WorldWitness, `IHeadGeneric, `IHeadLower, `IHeadLift, `IHeadOriginal, `IHeadExact, `IHeadStop, `IHeadCases, `IHeadDiverge, `IHeadFinal] do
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
#print axioms FrontierResearch.IdentityHead.invert
#print axioms FrontierResearch.IdentityHead.literal
#print axioms FrontierResearch.IdentityHead.ofIdentity
#print axioms FrontierResearch.IdentityHead.identityIff
#print axioms FrontierResearch.IdentityHead.productive
#print axioms FrontierResearch.IdentityHead.stepSub
#print axioms FrontierResearch.IdentityHead.Stop.left
#print axioms FrontierResearch.IdentityHead.Stop.non
#print axioms FrontierResearch.IdentityHead.Stop.apply
#print axioms FrontierResearch.IdentityHead.standard
#print axioms FrontierResearch.IdentityHead.Settles.left
#print axioms FrontierResearch.IdentityHead.Settles.prefix
#print axioms FrontierResearch.IdentityHead.reflect
#print axioms FrontierResearch.IdentityHead.neutral
#print axioms FrontierResearch.IdentityHead.split
#print axioms FrontierResearch.IdentityHead.Ambient.fixed
#print axioms FrontierResearch.IdentityHead.Ambient.impossible
#print axioms FrontierResearch.IdentityHead.closed
#print axioms FrontierResearch.IdentityHead.infinite
#print axioms FrontierResearch.IdentityHead.divergence
#print axioms FrontierResearch.IdentityHead.nfStop
#print axioms FrontierResearch.IdentityHead.Normalizes.applyVar
#print axioms FrontierResearch.IdentityHead.fromNormal
#print axioms FrontierResearch.IdentityHead.normalIff
#print axioms FrontierResearch.IdentityHead.excluded
#print axioms FrontierResearch.IdentityHead.originalCases
#print axioms FrontierResearch.IdentityHead.worldCases
#print axioms FrontierResearch.IdentityHead.admittedType
#print axioms FrontierResearch.IdentityHead.fromExposure
#print axioms FrontierResearch.IdentityHead.closedFailure
#print axioms FrontierResearch.IdentityHead.normal
#print axioms FrontierResearch.IdentityHead.stops
#print axioms FrontierResearch.IdentityHead.globalStops
#print axioms FrontierResearch.IdentityHead.starStops
