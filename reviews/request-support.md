# Checking the context argument

14 December 2026 · [Issue 117](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/117) · [A108](../research/approaches/A108.md) · [C082](../research/claims/C082.md) · [Appendix B](../output/pdf/finite-plans.pdf) · [LaTeX](../paper/finite-plans.tex)

## Claim and boundary

[Theorem 5](../formal/FrontierResearch/RequestSupportMin.lean#L86-L101) is conditional on a trap for the given specification, or via C081 on failure of historical EP there. The split covers the free variables of the term. It does not say that the entire derivation can be checked in the smaller context. The proof retains every binder. There is no weakening or strengthening of the family predicate.

[Proposition 6](../formal/FrontierResearch/RequestSupportTest.lean#L43-L51) applies to all reducts, including the input. The head and the argument variable in either displayed shape refer to the starting context. The result is existence at unbounded context lengths. It does not rule out the two shapes as isolated members, bound their number on a particular path, or classify all non-simple terms. In particular [Q014](../research/questions/Q014.md) and the unrestricted question remain open.

This depends on [C081](../research/claims/C081.md) at [public main 07d544f](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/07d544fe9040eac4404b455af7740a7dd77c2089). The [paper reviewer](finite-plans.md#rechecking-the-loop) confirmed on the final rereading that the inherited ordinary sorting suffices and withdrew the remaining objection to Appendix A. No R invariant at all later stages is needed. The [historical and printed orientations](../sources/README.md#which-way-does-the-arrow-go) remain separate.

## Targeted tests

1. At n = 0 the external head cannot exist. [Lookup](../formal/FrontierResearch/RequestSupport.lean#L39-L51) proves the strict index bound needed in the minimum argument. Without that premise the arithmetic alone would allow discarding more declarations than are present.
2. A lambda in the domain of a product counts even when the codomain is a literal sort. [Annotation](../formal/FrontierResearch/RequestSupportTest.lean#L53-L58) fails the check because its variable is newly bound.
3. Both [controls](../formal/FrontierResearch/RequestSupportControl.lean#L8-L73) use two sorts with genuinely multivalued relations. An application whose result type is the fresh variable need not decrease the prefix. A different argument containing the variable can still have a closed reduct. Both examples have R typings. No failure of postponement follows.

## Formal verification

[6a8b771](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/6a8b77169238b56b2d049ade55ab64e10cb237d9) · Formal tree `92ba870d3d069ccf578819c8f3b9dced5176eac0`. All four modules built separately and in the combined Lean 4.33.1 library. Of 22 new audited theorems two use no axioms, one uses only propext, one only Quot.sound, eleven use both and seven add Classical.choice. The last group includes the minimum support conclusion, since the cover and the construction of a family use classical logic. The earlier [inventory](../formal/audit.json) entries are unchanged.

In a clean committed local clone with a copy of the Lake build cache, `LEAN_NUM_THREADS=1 python3.12 scripts/check_formal.py` passed. Exact audits covered 2,479 declarations and fresh kernel replay covered 391 local modules. This does not rely on a second full build from an empty cache.

## Independent Lean reading

A separate Codex reader checked all four modules against the definition of Trap. The reader reconstructed the common reduct proof for [Drops.red](../formal/FrontierResearch/RequestSupport.lean#L23-L26), the substitution of a separately reduced argument in a reduced codomain and the strict lookup bound. The reader checked the empty suffix and empty prefix separately, the shift of the cutoff under products and lambdas and both applications in Example 2. They found no error in the necessary condition and emphasized that it does not exclude later returns to the displayed shapes along a selected path. Each plan may lead to a different member. No claim about every path is part of the theorem.

## Independent paper reading

A fresh reader started from [Adams](https://tlca.di.unito.it/opltlca/opltlcasu30.html) and [Poll](https://kar.kent.ac.uk/21695/), then read the [article with Appendix B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/cb49769a8ea6336890847e9a690642843b7b528e) before any Lean or project notes. The reader checked the suffix convention, newly bound indices, lambdas in annotations, both short assignments and both two-sort examples. The historical use here is exactly as on page 1. The type to be obtained in the conclusion must reduce to the existing assignment. The printed rule takes the reverse direction.

The reader requested three clarifications. Appendix B now recalls that the family contains ordinary requests and labels the application with both terms. On the proposal to select the plan according to the argument reductions, we retained the stronger statement. [Result](../formal/FrontierResearch/RequestSupport.lean#L60-L76) is by induction on **any** call plan. Its application uses the original argument. Only afterwards do we reduce the instantiated type, using the independent argument reduct. [Drops.instantiate](../formal/FrontierResearch/RequestSupport.lean#L32-L37) proves the point. The plan selection in Lemma 2 serves another purpose, to keep a whole cone inside the trap. We made these steps explicit and rechecked the changed proof against the formal argument. No objection to the theorem statement was raised.

## Publication checks

The [appendix revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/5ee47fb7d77a64739fd6d75e92ba1f525caadb52) preserves the previous TeX prefix exactly through Appendix A. All five earlier pages rendered identically at 1110 pixels on the long side. We inspected the two new pages. All 20 prior PDF URI targets remain, with seven additional ones. Of 27 distinct targets, 23 are checked paths and ranges in two ancestor revisions. The three DOI targets resolved with HTTP 200 and the TLCA PDF range returned HTTP 206. Page sizes are A4, fonts are embedded and all link rectangles are on the page.

Both the clean-clone build `python3.12 paper/compile.py finite-plans` and the standalone Tectonic 0.17.0 command in the source header matched the committed PDF byte for byte.

* LaTeX SHA-256 `3c84ff2f96df97658b2df8babdf9c11db39d60222616f958e9b03e5e8f347df1`
* PDF SHA-256 `c527493a5078b7a21594992956bedf446fc065837d7e9898a43fc6741ff720b9`

See [issue 117](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/117) for the final revision, clean reproduction, public readback and CI.
