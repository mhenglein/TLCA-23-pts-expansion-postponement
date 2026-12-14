import Lean
import BelowGood

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`BelowLocate, `BelowPrefix, `BelowNormal, `BelowSupply, `BelowCompare, `BelowGood] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms FrontierResearch.BelowDomain.change
#print axioms FrontierResearch.BelowDomain.liftCall
#print axioms FrontierResearch.BelowDomain.locate
#print axioms FrontierResearch.BelowDomain.Blocked.separate
#print axioms FrontierResearch.BelowDomain.Blocked.miss
#print axioms FrontierResearch.BelowDomain.Prefix.before
#print axioms FrontierResearch.BelowDomain.Prefix.form
#print axioms FrontierResearch.BelowDomain.Blocked.loss
#print axioms FrontierResearch.BelowDomain.Blocked.forces
#print axioms FrontierResearch.BelowDomain.subSpine
#print axioms FrontierResearch.BelowDomain.redSpine
#print axioms FrontierResearch.BelowDomain.literalLambda
#print axioms FrontierResearch.BelowDomain.normalPrefix
#print axioms FrontierResearch.BelowDomain.Blocked.noNormalReturn
#print axioms FrontierResearch.BelowDomain.Found.excludes
#print axioms FrontierResearch.BelowDomain.infer
#print axioms FrontierResearch.BelowDomain.returnsNormal
#print axioms FrontierResearch.BelowDomain.normal
#print axioms FrontierResearch.BelowDomain.Map.id
#print axioms FrontierResearch.BelowDomain.Map.up
#print axioms FrontierResearch.BelowDomain.Map.comp
#print axioms FrontierResearch.BelowDomain.Map.singleArg
#print axioms FrontierResearch.BelowDomain.Map.under
#print axioms FrontierResearch.BelowDomain.Reach.before
#print axioms FrontierResearch.BelowDomain.Reach.sub
#print axioms FrontierResearch.BelowDomain.product
#print axioms FrontierResearch.BelowDomain.reachable
#print axioms FrontierResearch.BelowDomain.cofinal
#print axioms FrontierResearch.BelowDomain.Row.sub
#print axioms FrontierResearch.BelowDomain.expose
#print axioms FrontierResearch.BelowDomain.Row.form
#print axioms FrontierResearch.BelowDomain.Blocked.impossible
#print axioms FrontierResearch.BelowDomain.Found.impossible
#print axioms FrontierResearch.BelowDomain.good
#print axioms FrontierResearch.BelowDomain.reduct
#print axioms FrontierResearch.BelowDomain.closed
