import Lean
import SoleRedexReturn

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`FixedRegularity, `FixedRegularityFixed, `ShortContext, `ShortContextPack, `SoleRedex, `SoleRedexFixed, `SoleRedexIdentity, `SoleRedexSorted, `SoleRedexReturn] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms FrontierResearch.SoleRedex.read
#print axioms FrontierResearch.SoleRedex.write
#print axioms FrontierResearch.SoleRedex.probeIff
#print axioms FrontierResearch.SoleRedex.enclose
#print axioms FrontierResearch.SoleRedex.unbox
#print axioms FrontierResearch.SoleRedex.copySorted
#print axioms FrontierResearch.SoleRedex.copyCut
#print axioms FrontierResearch.SoleRedex.packCut
#print axioms FrontierResearch.SoleRedex.before
#print axioms FrontierResearch.SoleRedex.Step.one
#print axioms FrontierResearch.SoleRedex.Step.unique
#print axioms FrontierResearch.SoleRedex.Step.nf
#print axioms FrontierResearch.SoleRedex.ofCopies
#print axioms FrontierResearch.SoleRedex.toCopies
#print axioms FrontierResearch.SoleRedex.specializes
#print axioms FrontierResearch.SoleRedex.necessary
#print axioms FrontierResearch.SoleRedex.Step.only
#print axioms FrontierResearch.SoleRedex.Step.dev
#print axioms FrontierResearch.SoleRedex.universal
#print axioms FrontierResearch.SoleRedex.single
#print axioms FrontierResearch.SoleRedex.copiesOf
#print axioms FrontierResearch.SoleRedex.copiesIff
#print axioms FrontierResearch.SoleRedex.closed
#print axioms FrontierResearch.SoleRedex.six
#print axioms FrontierResearch.SoleRedex.Fixed.Input.src
#print axioms FrontierResearch.SoleRedex.Fixed.Input.supply
#print axioms FrontierResearch.SoleRedex.Fixed.Input.tagged
#print axioms FrontierResearch.SoleRedex.Fixed.tagNF
#print axioms FrontierResearch.SoleRedex.Fixed.spineEq
#print axioms FrontierResearch.SoleRedex.Fixed.Input.step
#print axioms FrontierResearch.SoleRedex.Fixed.Input.initial
#print axioms FrontierResearch.SoleRedex.Fixed.Input.source
#print axioms FrontierResearch.SoleRedex.Fixed.Input.project
#print axioms FrontierResearch.SoleRedex.Fixed.codeFacts
#print axioms FrontierResearch.SoleRedex.Fixed.Request.input
#print axioms FrontierResearch.SoleRedex.Fixed.necessary
#print axioms FrontierResearch.SoleRedex.Fixed.project
#print axioms FrontierResearch.SoleRedex.Fixed.closed
#print axioms FrontierResearch.SoleRedex.Fixed.small
#print axioms FrontierResearch.SoleRedex.Fixed.universalFive
#print axioms FrontierResearch.SoleRedex.Fixed.singleFive
#print axioms FrontierResearch.SoleRedex.Fixed.universal
#print axioms FrontierResearch.SoleRedex.Fixed.single
#print axioms FrontierResearch.SoleRedex.Erase.one
#print axioms FrontierResearch.SoleRedex.Erase.unique
#print axioms FrontierResearch.SoleRedex.Erase.parallel
#print axioms FrontierResearch.SoleRedex.Erase.complete
#print axioms FrontierResearch.SoleRedex.Erase.only
#print axioms FrontierResearch.SoleRedex.Fixed.Input.idTagged
#print axioms FrontierResearch.SoleRedex.Fixed.Input.idStart
#print axioms FrontierResearch.SoleRedex.Fixed.Input.erase
#print axioms FrontierResearch.SoleRedex.Fixed.Input.idInstance
#print axioms FrontierResearch.SoleRedex.Fixed.Input.idSource
#print axioms FrontierResearch.SoleRedex.Sorted.wellFormed
#print axioms FrontierResearch.SoleRedex.Sorted.acceptAt
#print axioms FrontierResearch.SoleRedex.Sorted.checkNF
#print axioms FrontierResearch.SoleRedex.Sorted.insideNF
#print axioms FrontierResearch.SoleRedex.Sorted.normal
#print axioms FrontierResearch.SoleRedex.Sorted.erase
#print axioms FrontierResearch.SoleRedex.Sorted.restore
#print axioms FrontierResearch.SoleRedex.Sorted.project
#print axioms FrontierResearch.SoleRedex.Sorted.necessary
#print axioms FrontierResearch.SoleRedex.Sorted.failure
#print axioms FrontierResearch.SoleRedex.Sorted.Failure.excludes
#print axioms FrontierResearch.SoleRedex.Sorted.Failure.refutes
#print axioms FrontierResearch.SoleRedex.Sorted.Miss.result
#print axioms FrontierResearch.SoleRedex.Sorted.universal
#print axioms FrontierResearch.SoleRedex.Sorted.single
#print axioms FrontierResearch.SoleRedex.Sorted.universalFailure
#print axioms FrontierResearch.SoleRedex.Sorted.singleFailure
#print axioms FrontierResearch.SoleRedex.Sorted.principal
#print axioms FrontierResearch.SoleRedex.Sorted.agree
#print axioms FrontierResearch.SoleRedex.Sorted.tagReturn
#print axioms FrontierResearch.SoleRedex.Sorted.restoreSort
#print axioms FrontierResearch.SoleRedex.Sorted.openResult
#print axioms FrontierResearch.SoleRedex.Sorted.pointwise
#print axioms FrontierResearch.SoleRedex.Sorted.missing
#print axioms FrontierResearch.SoleRedex.Sorted.control
