import Lean
import EdgeExact

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`EdgeBasic, `EdgePass, `EdgeCycle, `EdgeSolo, `EdgeExact] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms FrontierResearch.IdentityEdge.atK
#print axioms FrontierResearch.IdentityEdge.disjoint
#print axioms FrontierResearch.IdentityEdge.apart
#print axioms FrontierResearch.IdentityEdge.atSort
#print axioms FrontierResearch.IdentityEdge.stableNF
#print axioms FrontierResearch.IdentityEdge.smallK
#print axioms FrontierResearch.IdentityEdge.monomorphic
#print axioms FrontierResearch.IdentityEdge.varLower
#print axioms FrontierResearch.IdentityEdge.consume
#print axioms FrontierResearch.IdentityEdge.passes
#print axioms FrontierResearch.IdentityEdge.narrow
#print axioms FrontierResearch.IdentityEdge.accept
#print axioms FrontierResearch.IdentityEdge.first
#print axioms FrontierResearch.IdentityEdge.upperI
#print axioms FrontierResearch.IdentityEdge.triple
#print axioms FrontierResearch.IdentityEdge.run
#print axioms FrontierResearch.IdentityEdge.last
#print axioms FrontierResearch.IdentityEdge.self
#print axioms FrontierResearch.IdentityEdge.back
#print axioms FrontierResearch.IdentityEdge.refute
#print axioms FrontierResearch.IdentityEdge.repeatIdentity
#print axioms FrontierResearch.IdentityEdge.alone
#print axioms FrontierResearch.IdentityEdge.forward
#print axioms FrontierResearch.IdentityEdge.safeK
#print axioms FrontierResearch.IdentityEdge.exactTest
#print axioms FrontierResearch.IdentityEdge.exactFailure
