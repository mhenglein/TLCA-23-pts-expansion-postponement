# Review of Three typed corners and expansion postponement

13 December 2026 · [Issue 94](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/94) · [PDF](../output/pdf/three-corners.pdf) · [Standalone LaTeX](../paper/three-corners.tex) · [C066](../research/claims/C066.md) · [Separate source audit](typed-diamond.md)

## Independent reconstruction

A fresh reader used the problem, the article and [C029](../research/claims/C029.md) before opening any Lean file. They reconstructed the four steps, the factorization W ↠ Z for **every** common reduct, both directions of the theorem and the examples. They found a gap in the initial account of context insertion and asked for two further clarifications.

1. Given b:B in Γ,x:A we need that assignment in Γ,h:H,x:A. The stated weakening rule adds a variable at the end. Page 2 now explains [typed substitution](../formal/FrontierResearch/Regular.lean#L50-L89) and [insertion](../formal/FrontierResearch/Regular.lean#L99-L124). First weaken the sorting of A and then extend the substitution by x.
2. A common reduct can change every earlier declaration. Lemma 3 now proves restoration by induction on the length of the dependent prefix, transporting the entire remaining derivation.
3. The typing obtained for the last argument of h need not be assumed independent of h in its assigned type. Page 3 now states the stronger form of [strengthening](../formal/FrontierResearch/Thin.lean#L116-L131) for a reduct of a weakened subject in a valid context.

The same reader accepted these changes on rereading. They found no remaining textual blocker given the cited metatheory and direct-call theorem. This is an equivalence. The existence of a typing for each fourth corner is unresolved.

## Comparison with the proof

The [Lean modules at 15c597c](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/15c597cbdf59e443f212ade492642102b41d031b) were checked by a different reader. The main theorem is [peakCriterion](../formal/FrontierResearch/TypedDiamondTest.lean#L88-L89). Its forward implication uses ordinary subject reduction to recover some R typing. The paper obtains the particular sort e by irreducibility. [exactCriterion](../formal/FrontierResearch/TypedDiamondTest.lean#L101-L108) also uses that stronger inference. No R typing of intermediate subjects is required. For the return, [reopen](../formal/FrontierResearch/TypedDiamond.lean#L74-L83) keeps the original context even if every domain has been reduced. [drop](../formal/FrontierResearch/Thin.lean#L118-L131) applies to a reduct of the weakened subject. The argument needs no inhabitant of h's type. An independent restatement in Lean unfolded the full final expansion disjunction, both R premises and both raw paths. A second restatement expanded all four arrows, the direction from W to Z and both incomparability hypotheses. Both elaborated.

The paper uses the [earlier direct-call theorem](../research/claims/C029.md) as an established equivalence. It assumes no positive answer to that test. The [diagonal proposal](../notes/parallel-readings.md#five-nodes-and-a-dependent-change) supplied a related pair of terms. The universal question and [Q014](../research/questions/Q014.md) remain open here. The failed example on page 4 omits the three input typings.

## A separate check on the returned type

As a scope check the lead ran the following Lean example against 15c597c. It uses [sort recovery](../formal/FrontierResearch/ProductHead.lean#L49-L59) and [joint comparison](../formal/FrontierResearch/SortPaths.lean#L103-L106). In Ω, any R typing on an actual reduct of an e-sorted term can be upgraded to sort e on that same reduct. This still requires a typing at a reduct. It does not move the judgement back to the fourth corner. It is a local test, outside the 1,964-declaration inventory. To repeat it, save the code outside the repository and run `lake env lean /path/to/Check.lean` from a built `formal/` checkout.

```lean
import FrontierResearch.TypedDiamondControl
namespace FrontierResearch.TypedDiamond
open Universal SortPaths Tm Erasing
private theorem axFresh {a b : Code} (h : Ω.ax a b) : (a = none ↔ b = none) := by
  cases a <;> cases b <;> simp_all [Ω]
private theorem ruleFresh {a b c : Code} (h : Ω.rule a b c) : (b = none ↔ c = none) := by
  cases b <;> cases c <;> cases a <;> simp_all [Ω]
private theorem same {s t : Code} (j : Joint Ω s t) : (s = none ↔ t = none) := by
  induction j with
  | diag => rfl
  | ax h k => exact (axFresh h).symm.trans (axFresh k)
  | prod h k _ _ _ i => exact (ruleFresh h).symm.trans (i.trans (ruleFresh k))

example {Γ : List Term} {M X T : Term} (x : R Ω Γ X e)
    (h : R Ω Γ M T) (c : Red X M) : R Ω Γ M e := by
  have d := Subject.reduction (Subject.sound x) c
  obtain ⟨s,v⟩ := ProductHead.someSort h d
  cases (same (joint (Subject.sound v) (Subject.sound x) (Conv.red c).symm)).mpr rfl
  exact v
end FrontierResearch.TypedDiamond
```

## Reproduction

The lead ran `python3.12 paper/compile.py three-corners` with Tectonic 0.17.0 and a one-worker, 120-second bound. A standalone rebuild in a new empty directory using only the TeX file and its header command gave identical PDF bytes. The four page renders, A4 dimensions, margins, Latin Modern fonts, text, references and annotation bounds were inspected. The initial link audit found an out-of-range ending line on the controls. The final reference ends at line 93. All 25 distinct targets returned HTTP 200. The 23 repository links pin the proof revision and pass local path and fragment checks there. The final change extended two line ranges through the ends of the proofs. All four rasterized pages and extracted text stayed byte-identical. The earlier 17 papers retain their source files, PDF files and URLs.

| File | SHA-256 |
| --- | --- |
| three-corners.tex | 10719db056c0c69cc49d853bc4216b61ad9ad5626b29dd23a0c3eb3527d3af9d |
| three-corners.pdf | 02ab0550a0f647e9730a118352d842c61ca5b6fee5417b05867263d1b48dc8df |

See [issue 94](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/94) for the published revision, GitHub byte comparisons and CI.
