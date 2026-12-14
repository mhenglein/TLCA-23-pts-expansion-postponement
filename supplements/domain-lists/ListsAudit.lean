import Lean
import DomainLocate

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`DomainPaths, `DomainReplay, `DomainSite, `DomainLocate] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms FrontierResearch.DomainLists.Match.length
#print axioms FrontierResearch.DomainLists.Forms.change
#print axioms FrontierResearch.DomainLists.ofStable
#print axioms FrontierResearch.DomainLists.Mismatch.ne
#print axioms FrontierResearch.DomainLists.Mismatch.long
#print axioms FrontierResearch.DomainLists.Record.build
#print axioms FrontierResearch.DomainLists.returnUnder
#print axioms FrontierResearch.DomainLists.read
#print axioms FrontierResearch.DomainLists.rebuild
#print axioms FrontierResearch.DomainLists.critical
#print axioms FrontierResearch.DomainLists.Site.mismatch
#print axioms FrontierResearch.DomainLists.Site.incompatible
#print axioms FrontierResearch.DomainLists.locate
#print axioms FrontierResearch.DomainLists.ofCompare
#print axioms FrontierResearch.DomainLists.missing
#print axioms FrontierResearch.DomainLists.infer
#print axioms FrontierResearch.DomainLists.exactSort
#print axioms FrontierResearch.DomainLists.noConflict
#print axioms FrontierResearch.DomainLists.remaining
