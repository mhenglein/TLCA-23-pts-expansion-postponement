# A loss need not display the head pattern anywhere

14 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7718035282) · [Head test](2026-12-14-head-provenance.md) · [Paired-binder translation, Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/7649cb31f8c915816ed749ef9c59179f6fcdda86/notes/route-a-trace.md#mark-a-whole-judgment)

**Question and test.** Could the sufficient negative criterion on first products be necessary inside each lost judgment? Check all product positions, especially the intermediate dummy binder of the Route A translation. Use the judgment reflection of that argument as an explicit informal dependency. This concerns the product shape itself, including direct calls.

**Conditional result.** If universal historical EP fails, then in some specification there is an ordinarily sorted literal product with no R-sorted reduct, yet **no subterm of any reduct** can pass even the first product inspection. Conversely such a loss refutes historical EP by irreducibility of the assigned sort. No actual failure is established.

1. By [C092](../research/claims/C092.md#proof), failure gives a closed C of ordinary sort e with no reduct of any R sort in Ω⁺. Take the permanently lost development of the closed call f a. Its ordinary sort follows by soundness of the initial R proof and ordinary subject reduction. In this system e:e and (e,e,e) hold. Thus W = Πr:e.C has ordinary sort e and no R-sorted reduct. Indeed a product sorting would sort a reduct of the weakened C under r:e. Discharge r by exact substitution of e for r, including in the reduction.
2. Add a fresh ξ with ξ:ξ and rules (ξ,s,s) for old s, leaving the old table intact. In w:ξ,t:w use the linked translation E. Each product and lambda gains an unused inner binder d:w, and E(f a) = E(f) E(a) t. Ordinary typing translates by the same rule induction as R typing, since an old beta contraction translates to two and hence conversion translates. In particular E(W) is a product of ordinary sort e. By the Route A R reflection and reduction erasure, sorting any of its reducts in R would sort a reduct of W. The context is R-valid.
3. In the reduction-closed grammar of that proof, write M for an encoded expression. The only products in any intermediate syntax are paired products Πx:A.Πd:w.B and their inner Πd:w.B, with B in M. Substitution preserves absence of d because it is fresh. At the paired product the codomain binds an unused variable. It cannot have the required form Πk:Z.k a. At the inner product its codomain B, if a product, is paired, so the body of B is itself a product and cannot be k a either. This covers products inside annotations and arguments. A head computation from any subterm can be performed in place by compatible reduction. Consequently even its first product, if reached, must fail the inspection.

This rules out extracting such a witness from **each** failure just by selecting subterms and reducing, unless EP already holds. It leaves open extracting a witness by changing the encoding, or finding one elsewhere. In particular the marking changes the specification. Independent review checked the implication conditional on the cited reflection and erasure. The [parallel identity check](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136#issuecomment-7717988676) concerns a different syntactic feature. Historical EP remains open.

## Correction on 15 December

[Review](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7749853592) identified an unsupported use of [C089](../research/claims/C089.md#proof) in [the original step 1](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7718074043) at 70806ae. C089 also uses the test with unchanged local variables to reopen the result. Failure of just the closed specialization test does not follow by that argument. See [C100](../research/claims/C100.md) and [C103](../research/claims/C103.md) on the distinction between a sixth-round failure and a later one. Step 1 above accepts the later loss. No subsequent step or use of the paired-binder conclusion requires that C itself be a normal expression specialized by a closed normal supply.

This extraction, including the quantifier over specifications, was checked through Lean stdin from `formal/` at 3d92ee3 using the existing declarations. The axioms reported were propext, Classical.choice and Quot.sound. The translation and its reflection are still ordinary arguments.

```lean
import FrontierResearch.ClosedReturnLong
namespace FrontierResearch
open ClosedReturn Regular Tm NormalTelescope
universe u
theorem closedLossOfFailure (h : ¬ ∀ (I : Type u) (Q : Spec I), EP Q) :
    ∃ C, D system [] C (sort none) ∧ Lost system [] C := by
  obtain ⟨L,b,a,_,d⟩ := universalCounter.mp h
  obtain ⟨k,_,g⟩ := d.loss
  have r : R system [] (app (lam L b) a) (sort none) := d.toData.early 0 (by decide)
  exact ⟨_,Subject.reduction (Subject.sound r) (Budget.steps k _).red,g⟩
#print axioms closedLossOfFailure
end FrontierResearch
```
