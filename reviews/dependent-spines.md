# Review of the open-codomain descent

14 December 2026 · [C094](../research/claims/C094.md) · [A120](../research/approaches/A120.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Scope and dependencies

* The support predicate comes from [C019](../research/claims/C019.md). [C027](../research/claims/C027.md) and [C055](../research/claims/C055.md) already use open codomains to test variable applications. C094 extracts an actual unsupported application or a sort conflict, with choices at the application and iteration from any failed sort in a valid context. The older pair test is not assumed.
* [C040](../research/claims/C040.md) uses direct calls in syntax. Its finite tree cannot by itself justify induction for all first products in C094. The new record also reports uses from the extra children and covers product binders. The substitution proof reflects the new index through the lifted map. The proof with a stored child uses ordinary subject reduction and the child induction, without assuming R subject reduction. In stockAt the old-index condition follows by renaming the record as a whole, so a hidden call cannot create a dependency on a younger declaration.
* [Miss.generic](../formal/FrontierResearch/DependentSpineLoss.lean) transports a sort via C093 for every compatible fitting declaration. The choice used to continue has an R-sorted assignment Y. The ordinary proof under Y converts the new variable to the domain of the exposed product. It requires neither an R sorting of this product nor a converse transport rule.
* The successor of a rule step joins the supported and ordinary assignments. The join has the ordinary sort, which cannot be recovered below it in R. The rule obstruction fixes one sort of the domain. In a functional system or with products for all pairs, every link is an application link. C084 needed a normal form for a different witness, an inhabited failed return. The open codomain here need not be inhabited.

## Independent reading

A read-only reviewer checked the hidden reports, older-declaration induction, loss quantifiers, sort conflict, choices and C092 hypotheses. No gap found. Three cautions were confirmed in the text.

1. Visit permits an extra first-product child even without a recorded demand. Outside permits any actual context lookup. The formal conclusion locates a finite path, without specifying a minimal record or insisting on a literal subterm.
2. An application loses every sort under the chosen immediate extension. A rule step only loses its requested sort. Both extensions are real context growth.
3. The policy is universally quantified before the path. Unending does not require that the first request be missing. The reverse implication in the C092 criterion uses a later request and is global.

The reviewer also noted that a sorted independent reduct under the original product domain could be strengthened and weakened to Y. This would contradict generic loss. The current fork statement retains the stronger raw obstruction at Y.

## Checks

Proof revision `92d94a56bf03acee70ef8fc42c007dd28ef7d2c2`, formal tree `c789a926d73568d31055a7e87833a318f811a825`. Lean 4.33.1 with one worker passed `lake build FrontierResearch` and `python3.12 scripts/check_formal.py` with 3,373 audited declarations and fresh kernel replay of 539 local modules. Among 72 new theorem audits, 13 use no axioms, three use propext, 34 use propext and Quot.sound, and 22 add Classical.choice. No new axioms or holes. No finite computation decides EP.

The generated registry index passed its consistency check and all 38 infrastructure tests passed. The separate clean reproduction receipt is recorded on the issue.
