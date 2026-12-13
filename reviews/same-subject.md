# Review of the common reduct criteria

13 December 2026 · [Issue 92](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/92) · [C065](../research/claims/C065.md) · [Rules](../research/problem.md) · [Proof a0e9c7d](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/a0e9c7db03c29029f152e4b7779b370a1e790403)

## Mathematical reading

An independent mathematical reader reconstructed the criterion and found no counterexample. In their reading the crucial strengthening is the alternative to convertible assignments. The left type has a literal chain of products. Keeping the same domains permits the original application, but rebuilding a lambda also requires a sorting of the modified chain. The two possible outputs in [Tail.form](../formal/FrontierResearch/SameSubject.lean#L34-L52) suffice. The proof does cover applications. In the incomparable example the ordinary b premise fails on X itself.

For the closed product test the reader distinguished the forward path, the reverse path using ordinary subject reduction, and the incomparable case. In that last case the two one-step reductions supply a term, with no R derivation for it. The local result can upgrade an R typing once one exists. It cannot supply existence by itself.

## Lean reading

A separate reader checked the [five modules](../formal/FrontierResearch/SameSubjectControl.lean) at a0e9c7d. They found no missing case in the induction over the five term forms, the two kinds of product rules or the two ways one of the inputs may reduce to the other. The comparison keeps every domain in the literal chain on the R side and copies any later reductions of those domains. The application consumes the existing argument at the original R domain.

* [promote](../formal/FrontierResearch/SameSubjectTest.lean#L60-L61) requires R sort a. [exactB](../formal/FrontierResearch/SameSubjectTest.lean#L63-L70) uses sort recovery and the class comparison to remove that requirement. Both need an ordinary b assignment on the same subject. In [reverse](../formal/FrontierResearch/SameSubjectTest.lean#L80-L87) the path from Y starts at a term with R sort b. An answer somewhere below Y alone need not give that path. Raw β reduction is confluent. Its joining paths may go strictly further down.
* The [common reduct](../formal/FrontierResearch/SameSubjectPairs.lean#L11-L21) requires just an R assignment at the endpoint. The reverse implication relies on the [closed identity test](closed-identity.md) and its earlier reductions. The first two sortings of the square are in P and the returned typing is in Q. There is no type or term size bound. The [printed rule](../research/claims/C001.md) is outside this equivalence.
* The lead also elaborated the three statements separately, spelling out the existential types, both raw paths and the four square hypotheses. The all-specification test was compared with the full disjunction in [Final](../formal/FrontierResearch/Rules.lean#L87-L93), including the sorting of the target type. The first test file used explicit binders for implicit arguments. Correcting the test binders left the statements and proof sources unchanged.

## Independent controls

The source reader pointed out that the [regression examples](../formal/FrontierResearch/SameSubjectControl.lean) themselves call the theorem. The lead therefore checked these two proofs separately in Lean, importing only the earlier identity construction. The positive test builds the final assignment directly. The negative one uses ordinary generation and terminality. The common reduct itself already has an [independent derivation](../formal/FrontierResearch/SingletonControl.lean#L38-L42) which lifts from P to Q.

```lean
import FrontierResearch.ClosedIdentityControl
namespace FrontierResearch.OneEntry
open Tm Label Identity Uniqueness Regular ExtraArgument.Fixed
open PairWitness (up)

example : R Q [] (app (lam (sort a) (up (wrap Control.W))) (sort a)) (sort b) := by
  have s : R Q [] (sort a) (sort a) := .ax Ax.first
  have t : R Q [] (sort b) (sort b) := .ax Ax.second
  have w := extend Control.answer.1
  exact .app (B := sort b)
    (.abs (.wk w s) (.prod s (.wk t s) (Rules.keep Rule.outer))) s

example : ¬ D Q [] (wrap Control.U) (sort b) := by
  intro h
  cases view h with
  | prod x y r c =>
    cases sortEq c
    cases view x with
    | ax i v =>
      cases sortEq v
      cases i
      cases r
      rename_i k
      cases k
      obtain ⟨_,_,_,j,_⟩ := SortPaths.active y
      cases j with
      | keep f => exact gate.terminal f

end FrontierResearch.OneEntry
```

To repeat the controls from a built checkout, put the code block in a separate Lean file, enter `formal/` and run `lake env lean /path/to/Control.lean`.

## Verification

Lean 4.33.1 checked the five new modules. Of the 28 additional reports, two use no axioms, three use only propext, 19 use propext and Quot.sound, and four also use Classical.choice. In a clean source clone at a0e9c7d with Lake cache reuse, `LEAN_NUM_THREADS=1 python3.12 scripts/check_formal.py` passed 1,944 exact axiom checks and fresh kernel replay of all 310 modules. See [issue 92](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/92) for the combined revision and readback.

**Remaining question.** Is even one reduct common to both incomparable inputs typable in R? The displayed one is an obvious candidate. A negative answer requires ruling out every possible common reduct, including reducts outside the path from the displayed one.
