import Lean
import DomainTable

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`DomainPaths, `DomainReplay, `DomainSite, `DomainLocate, `DomainSpine, `DomainPeak, `DomainDouble, `DomainTable] do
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
#print axioms FrontierResearch.DomainLists.constantTerm
#print axioms FrontierResearch.DomainLists.locate
#print axioms FrontierResearch.DomainLists.ofCompare
#print axioms FrontierResearch.DomainLists.missing
#print axioms FrontierResearch.DomainLists.infer
#print axioms FrontierResearch.DomainLists.exactSort
#print axioms FrontierResearch.DomainLists.noConflict
#print axioms FrontierResearch.DomainLists.remaining
#print axioms FrontierResearch.DomainLists.Layers.red
#print axioms FrontierResearch.DomainLists.Layers.sub
#print axioms FrontierResearch.DomainLists.Layers.eq
#print axioms FrontierResearch.DomainLists.Record.layers
#print axioms FrontierResearch.DomainLists.Spine.layers
#print axioms FrontierResearch.DomainLists.split
#print axioms FrontierResearch.DomainLists.Tail.distinct
#print axioms FrontierResearch.DomainLists.Critical.deep
#print axioms FrontierResearch.DomainLists.Peak.spine
#print axioms FrontierResearch.DomainLists.finish
#print axioms FrontierResearch.DomainLists.Site.trace
#print axioms FrontierResearch.DomainLists.peakOfMiss
#print axioms FrontierResearch.DomainLists.flat
#print axioms FrontierResearch.DomainLists.ordinaryEnd
#print axioms FrontierResearch.DomainLists.Gap.spine
#print axioms FrontierResearch.DomainLists.move
#print axioms FrontierResearch.DomainLists.productGap
#print axioms FrontierResearch.DomainLists.singleGap
#print axioms FrontierResearch.DomainLists.Gap.hit
#print axioms FrontierResearch.DomainLists.Hit.fails
#print axioms FrontierResearch.DomainLists.doubleCriterion
#print axioms FrontierResearch.DomainLists.Match.rigid
#print axioms FrontierResearch.DomainLists.ofRigid
#print axioms FrontierResearch.DomainLists.rigid
#print axioms FrontierResearch.DomainLists.accepts
#print axioms FrontierResearch.DomainLists.pair
#print axioms FrontierResearch.DomainLists.unstable
#print axioms FrontierResearch.DomainLists.twin
#print axioms FrontierResearch.DomainLists.incompatible
#print axioms FrontierResearch.DomainLists.possible
#print axioms FrontierResearch.DomainLists.noRanking
#print axioms FrontierResearch.DomainLists.control
#print axioms FrontierResearch.DomainLists.controlPeak
#print axioms FrontierResearch.DomainLists.recovers
