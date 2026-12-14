# Review of the domain descent with a fixed prefix

14 December 2026 · [A143](../research/approaches/A143.md) · [C117](../research/claims/C117.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Readback

1. Fixes k l sends every k+i to the variable l+i. Lifting, composing, weakening and plugging arbitrary arguments preserve this formula. The comparison allows any raw argument and any context for sort tests. Its ordinary soundness direction from EP uses the typing at each actual sort test. It needs no ordinary typing for the maps.
2. A mark may be copied or deleted when projecting across a parallel reduction. In a retained contraction the three component reductions give another ready site. At application the relation on assignments descends to instantiated codomains, with the argument changed by the marked step. At abstraction the smaller product induction handles the marked domain and body assignment before asking for the comparison's sorting response. The proof needs no subject reduction for R outside these conditions.
3. Flatness checks lambda annotations even inside product domains. In Covered.accept the flexible variables of an independent annotation may be given variable images without affecting the instance. This permits genuinely free ambient variables. The comparison need not decide acceptance. Flatness is sufficient. The C075 path condition differs and no strict containment of that whole class is asserted.
4. The literal selection runs backwards over the remaining abstractions. It stops at a typed one followed by a bare failed contractum. The actual has a convertible assignment by C089. The unchanged younger arguments are reapplied by the ordinary prescribed product. Closing all binders starts the path under the original supply and neither end position can be chosen. This construction concerns C116's specific predicate. C114's permanent loss is used separately and the two positions may differ.
5. Each later step uses a refusal and tests in some context. Weight only counts a charge when the path enters the annotation. The cap from the argument's own weight is already present at an internal beta step. The gain lemma therefore locates a used parameter inside a charged annotation in that case. For an external substitution the occurrence can be the entire annotation. The next refusal ensures rejection of that annotation after the substitution.

## Independent review

Two read-only passes checked the comparison, original-index invariant, later quantifiers and literal versus permanent loss. The first pointed out that an innermost rejection by itself need not concern the chosen link. The second confirmed the revised same-sequence result, including the quantifier over every realization of the selected links. Internal witnesses are existential on the stated reduction intervals. The later redex failures exclude answers, without necessarily excluding all R assignments.

## Verification

Proof commit `20aafb7b19ccef11b5a50a7c0e7345e16ec22870`, formal tree `e66f8d0319d8e85dec8bd03f038df169214fb993`. Single-worker umbrella build passed. The 123 new theorem audits report 13 with no axioms, one each with just propext or Quot.sound, 34 using both and 74 also using Classical.choice. No new axiom was introduced.

Lean 4.33.1 via `python3.12 scripts/check_formal.py` passed with 5,253 audited declarations and fresh kernel replay of 881 local modules. The registry build and check and all 38 Python 3.12.4 infrastructure tests passed. Clean reproduction of the committed records is reported on issue 122.
