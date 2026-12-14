import Lean
import BelowNormal

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`BelowLocate, `BelowPrefix, `BelowNormal] do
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
