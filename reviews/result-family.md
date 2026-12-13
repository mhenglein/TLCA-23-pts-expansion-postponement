# Independent readings of the substitution theorem

13 December 2026 · [Issue 60](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/60) · [C043](../research/claims/C043.md) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/b6ec5012bf4d885df82b6017221f18e70668f49b)

## Scope and tests

This is a sufficient condition for two changes in reduction-only typing. The condition quantifies over all ordinary typed variable maps and every finite list, including the empty one. Lists may choose a product without a sort premise. The actual typed argument to be substituted may have only an assignment convertible to the original declaration. No independent sorting of that assignment is needed. The second conclusion instead assumes a sorted replacement declaration. The [general question](../research/problem.md) remains open for the historical direction.

[FamilyTest](../formal/FrontierResearch/FamilyTest.lean) checks a hidden product with a free leaf, an assignment that must change, a proper substitution where the original domain is unavailable, and a neutral application at the leaf. In System F a newly bound variable can become the result and arbitrary finite lengths occur. In the one-sort diagonal system a lambda-free product can return a normal term containing a lambda. This is a counterexample only to testing the starting type alone.

## Mathematical reading before Lean

The reader used the original sheet, the problem statement and C043 without opening Lean or any earlier review. They reconstructed the conditional result, the empty list, the direction of the printed expansion, the change under the binder, the index calculation and the example with W and X. They asked for explicit map directions, the common level for the images, and a definition of meeting. They also asked whether absence of a meeting really forces a bad list. Sections 1, 5 and 7 now give the map and weakening facts and apply the theorem to each compatible pair of reducts, then negate stability. The example with H now specifies even the empty source. We cite C029 alongside C031.

One suggested requirement was a D sorting of the old domain from type correctness in both of the first two application cases. In Keep the R rule reduces just the assigned product domain to match the argument. It needs no conversion back. In Descend a D sorting is required for the map plugging in the argument. The change relation already stores exactly that sorting. See [applyTail](../formal/FrontierResearch/ResultFamily.lean#L87-L104). The reader called the hypothesis stronger than weak normalization. It is stronger than merely having a normal form for the input type. We make no comparison implying normalization of a whole specification.

## Formal reading

A separate reader inspected b6ec501 against the original sheet, D, R, the historical final step, the list and map definitions, the changes under binders, all application cases and the controls. They accepted both substitution and declaration change, with no hidden hypothesis of normalization, injectivity or functionality. They also checked that the exact equivalence in Ω uses the existing [two tests](../formal/FrontierResearch/NeutralCase.lean#L25-L57). The new failing-list condition is a consequence of the lack of an independent repair. It does not remove any input once that failure of repair is assumed. Neither remaining test follows. The original display has the opposite orientation. See [the comparison](../sources/README.md#which-way-does-the-arrow-go).

## Reproduction

Start with a clean checkout at `b6ec5012bf4d885df82b6017221f18e70668f49b` and a fresh output directory.

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output "$(mktemp -d -t TLCA-23-check.XXXXXXXX)/TLCA-23-result-family"
```

The [inventory](../formal/audit.json) adds 37 declarations. Seven have no axioms. Twenty-six, including the two substitution conclusions, use propext and Quot.sound. Only [misses, obstructs, restrict and criterion](../formal/FrontierResearch/FamilyRoute.lean#L99-L152) also use Classical.choice. These describe a failure by existential witnesses and carry it into the two-test equivalence.

On Python 3.12.5 and Lean 4.33.1 the 35 tests, infrastructure and gate passed. The formal step separately returned PASS for all 912 declarations in 131 modules with kernel replay. All 136 formal file hashes apart from the explanatory README matched. INFRASTRUCTURE_ONLY records that no research experiment ran. This check used installed runtimes.
