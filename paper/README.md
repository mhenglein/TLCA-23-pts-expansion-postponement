# Closed walks in the product rules

[Four pages and three proof appendices](../output/pdf/signed-rules.pdf) · [Source](signed.py) · [Paper review](../reviews/signed-paper.md) · [Proof](../research/claims/C036.md) · [Lean theorems](../formal/FrontierResearch/SignedRules.lean#L20-L73)

From the result sort of a product rule, move to either input. If every return to the starting sort uses an even number of moves to the domain, historical expansion postponement holds. This works for individual derivations as well as whole systems. Appendix A separates the printed direction and checks the converse on simple types. Appendices B and C prove the substitution property. Run `python3 paper/signed.py` with the dependencies listed below. Proof links use 85304bd.

# Alternating product rules

[Four pages and two proof appendices](../output/pdf/alternating-products.pdf) · [Source](alternating.py) · [Paper review](../reviews/alternating-paper.md) · [Proof](../research/claims/C034.md) · [Lean theorem](../formal/FrontierResearch/RuleColour.lean#L76)

Historical expansion postponement holds with arbitrary axioms when each product has the colour of its codomain and the opposite colour to its domain. The worked example uses both colours on the same type. The diagonal rule is outside the theorem. Run `python3 paper/alternating.py` with the dependencies listed below. Proof links use 45a9809.

# One unused binder

[Four pages and three proof appendices](../output/pdf/one-unused-binder.pdf) · [Source](constant.py) · [Paper review](../reviews/constant-paper.md) · [Root test](../research/claims/C025.md) · [Fixed system](../research/claims/C024.md)

The first argument of K is enough to test historical EP. The example shows why the assigned type must be allowed to reduce. Page 4 gives a fixed system and the version testing a closed term. The preservation test remains open. Rebuild with `python3 paper/constant.py` and the fonts below. Proof links use 06149d4.

# One application of two variables

[Four pages and two proof appendices](../output/pdf/two-variables.pdf) · [Source](pair.py) · [Review](../reviews/pair-paper.md) · [Full argument](../research/claims/C019.md)

A test of all specifications asks for any well-formed result of f x for independently declared variables. The paper gives both implications and shows where one extra sort is used. The test remains open. Run `python3 paper/pair.py` using the tools below. Lean links use af1236f.

# Keeping the codomain under the binder

[Four-page PDF](../output/pdf/stored-codomain.pdf) · [Source](marks.py) · [Review](../reviews/marks-paper.md) · [Full argument](../research/claims/C017.md)

Start here for historical EP from strong normalization of the binary marked calculus. The corollary for ordinary weak normalization uses a cited external theorem. Run `python3 paper/marks.py` with the tools below. The Lean links use f7f6de3.

# When one sort suffices

[Four-page PDF](../output/pdf/one-sort.pdf) · [Source](sorts.py) · [Review](../reviews/sorts-paper.md)

Start here for the equivalences with ★:★ and the limit of restoring exact types. The underlying one-sort question remains open. Run `python3 paper/sorts.py` with the tools below. The Lean links use fbe378b.

# Passing one lambda to another

[Four pages and four proof appendices](../output/pdf/passing-a-lambda.pdf) · [Source](functions.py) · [Review](../reviews/functions-paper.md) · [Full statement](../research/claims/C013.md)

Start here for the exact test after substitution and the case of disjoint domain and result sorts. The example on page 1 separates the printed rule from the historical question. Page 4 shows why the application proof can ask twice for a reduct of the same function.

Run `python3 paper/functions.py` using the fonts and tools listed below. The Lean links are pinned to ce97d0f.

# One open call tests cofinality

[Four-page PDF](../output/pdf/one-open-call.pdf) · [Source](probe.py) · [Review](../reviews/probe-paper.md)

Theorem 1 tests whether a relation on raw terms can follow any β reduction, possibly by reducing further. Theorem 2 realizes the test with a typed example. Theorem 3 isolates the product formation step still needed for historical EP.

Run `python3 paper/probe.py` using the tools listed below. The PDF links to revision 619d73a.

# One test for expansion postponement

[Four-page PDF](../output/pdf/parallel-development.pdf) · [Source](parallel.py) · [Review](../reviews/parallel-paper.md)

Theorem 1 gives an exact test for historical EP using one complete development of an abstraction. Theorem 2 shows that a type can require arbitrarily many rounds even when the term only needs one. The unrestricted test remains open.

Run `python3 paper/parallel.py` with the same tools as the first note below. This paper links to revision 609de5b. All notes share [layout.py](layout.py).

# One codomain for two premises

[Four-page PDF](../output/pdf/one-codomain.pdf) · [Source](build.py)

This note proves a local characterization and separates the printed replacement from historical EP. The unrestricted condition remains open here.

To rebuild, run `python3 paper/build.py` with ReportLab 4.4.9 on macOS using the STIX Two Text, Arial, Arial Bold and Arial Unicode fonts in the system supplemental fonts directory. The mathematical verification does not require these fonts. Use `python3.12 scripts/check_formal.py` with Lean 4.33.1.

The PDF links to the exact proof sources at be88607. The build uses ReportLab's invariant mode, so its internal timestamp is fixed.
