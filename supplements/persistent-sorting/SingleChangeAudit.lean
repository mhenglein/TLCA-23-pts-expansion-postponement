import Lean
import SingleChangeControl

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`SingleChange, `SingleChangeFixed, `SingleChangeControl] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms FrontierResearch.SingleChange.square
#print axioms FrontierResearch.SingleChange.developed
#print axioms FrontierResearch.SingleChange.backward
#print axioms FrontierResearch.SingleChange.Site.underBinder
#print axioms FrontierResearch.SingleChange.Site.typed
#print axioms FrontierResearch.SingleChange.Site.ordinary
#print axioms FrontierResearch.SingleChange.Site.unique
#print axioms FrontierResearch.SingleChange.Site.bodyIff
#print axioms FrontierResearch.SingleChange.Site.outputIff
#print axioms FrontierResearch.SingleChange.Site.meetIff
#print axioms FrontierResearch.SingleChange.universal
#print axioms FrontierResearch.SingleChange.single
#print axioms FrontierResearch.SingleChange.fixedUniversal
#print axioms FrontierResearch.SingleChange.fixedSingle
#print axioms FrontierResearch.SingleChange.onlyUniversal
#print axioms FrontierResearch.SingleChange.onlySingle
#print axioms FrontierResearch.SingleChange.missingUniversal
#print axioms FrontierResearch.SingleChange.missingSingle
#print axioms FrontierResearch.SingleChange.Input.simpleCall
#print axioms FrontierResearch.SingleChange.lowerBound
#print axioms FrontierResearch.SingleChange.sharp
#print axioms FrontierResearch.SingleChange.Site.repeatIff
#print axioms FrontierResearch.SingleChange.control
#print axioms FrontierResearch.SingleChange.strictUniversal
#print axioms FrontierResearch.SingleChange.strictSingle
