# Working papers on expansion postponement

[Read the latest paper](../output/pdf/result-family.pdf) · [Edit the LaTeX](result-family.tex) · [All papers](../README.md#working-papers) · [Verification](../reviews/result-family-paper.md)

**The unrestricted historical problem is open here.** The [source notes](../sources/README.md#which-way-does-the-arrow-go) distinguish Pollack and Poll's question from the printed TLCA arrow. Each paper links to the proof revision for its results. The earlier reviews below refer to those arguments. For the first ten LaTeX editions see [issue 55](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/55) and [publication checks](../reviews/publication.md).

## Build the papers

From the repository root, with Python 3.12 and Tectonic 0.17.0 on PATH, run

```sh
python3.12 paper/compile.py
```

Add a stem such as `signed-rules` to rebuild one paper. The [build script](compile.py) processes one paper at a time, sets a fixed source date, limits each process to 120 seconds and writes to [output/pdf](../output/pdf/). Tectonic fetches its LaTeX packages on first use. The checked bundle digest is `6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c`. A cold download that times out can resume on the next run.

Each article needs only its linked TeX source and the shared [tlca23.sty](tlca23.sty) from this project. The references are inline. There are no external figures. The first four pages of each paper give the main argument. Some have proof appendices. The formal check is separate. See [the Lean guide](../formal/README.md).

Edit the LaTeX and publish the matching PDF for every paper update. The older ReportLab scripts remain for the earlier review records. Those scripts used ReportLab 4.4.9 with the macOS supplemental STIX Two Text and Arial fonts. Their output now goes to ignored `work/reportlab/` to protect the published PDFs.

## Substitution at a reduced type

[Four pages](../output/pdf/result-family.pdf) · [LaTeX](result-family.tex) · [Paper review](../reviews/result-family-paper.md) · [Proof](../research/claims/C043.md) · [Lean](../formal/FrontierResearch/FamilySubst.lean#L78-L102)

This note treats exact substitution and a change of declaration at a type whose results after ordinary arguments all have lambda-free reducts. The supplied argument needs no independent sorting of its assigned type. The proof keeps track of the variable added by each binder. Compare the same dependent product in System F and a one-sort system. Links to the proof use b6ec501.

## Where an odd return must go

[Four pages](../output/pdf/component.pdf) · [LaTeX](component.tex) · [Paper review](../reviews/component-paper.md) · [Proof](../research/claims/C041.md) · [Lean](../formal/FrontierResearch/Component.lean#L41-L75)

One group of mutually reachable sorts must contain both an odd return and a sort meeting one of two rule conditions. This extends the [earlier parity result](../output/pdf/signed-rules.pdf). The proof uses the argument classes and comparison from that paper. The new calculation shows exactly when substituting a type argument can break the proof. The links point to fe440a7.

## Closed walks in the product rules

[Four pages and three proof appendices](../output/pdf/signed-rules.pdf) · [LaTeX](signed-rules.tex) · [Paper review](../reviews/signed-paper.md) · [Proof](../research/claims/C036.md) · [Lean theorems](../formal/FrontierResearch/SignedRules.lean#L20-L73)

From the result sort of a product rule, move to either input. If every return to the starting sort uses an even number of moves to the domain, historical expansion postponement holds. This works for individual derivations as well as whole systems. Appendix A separates the printed direction and checks the converse on simple types. Appendices B and C prove the substitution property. Proof links use 85304bd.

## Alternating product rules

[Four pages and two proof appendices](../output/pdf/alternating-products.pdf) · [LaTeX](alternating-products.tex) · [Paper review](../reviews/alternating-paper.md) · [Proof](../research/claims/C034.md) · [Lean theorem](../formal/FrontierResearch/RuleColour.lean#L76)

Historical expansion postponement holds with arbitrary axioms when each product has the colour of its codomain and the opposite colour to its domain. The worked example uses both colours on the same type. The diagonal rule is outside the theorem. Proof links use 45a9809.

## One unused binder

[Four pages and three proof appendices](../output/pdf/one-unused-binder.pdf) · [LaTeX](one-unused-binder.tex) · [Paper review](../reviews/constant-paper.md) · [Root test](../research/claims/C025.md) · [Fixed system](../research/claims/C024.md)

The first argument of K is enough to test historical EP. The example shows why the assigned type must be allowed to reduce. Page 4 gives a fixed system and the version testing a closed term. The preservation test remains open. Proof links use 06149d4.

## One application of two variables

[Four pages and two proof appendices](../output/pdf/two-variables.pdf) · [LaTeX](two-variables.tex) · [Review](../reviews/pair-paper.md) · [Full argument](../research/claims/C019.md)

A test of all specifications asks for any well-formed result of f x for independently declared variables. The paper gives both implications and shows where one extra sort is used. The test remains open. Lean links use af1236f.

## Keeping the codomain under the binder

[Four-page PDF](../output/pdf/stored-codomain.pdf) · [LaTeX](stored-codomain.tex) · [Review](../reviews/marks-paper.md) · [Full argument](../research/claims/C017.md)

Start here for historical EP from strong normalization of the binary marked calculus. The corollary for ordinary weak normalization uses a cited external theorem. The Lean links use f7f6de3.

## When one sort suffices

[Four-page PDF](../output/pdf/one-sort.pdf) · [LaTeX](one-sort.tex) · [Review](../reviews/sorts-paper.md)

Start here for the equivalences with ★:★ and the limit of restoring exact types. The underlying one-sort question remains open. The Lean links use fbe378b.

## Passing one lambda to another

[Four pages and four proof appendices](../output/pdf/passing-a-lambda.pdf) · [LaTeX](passing-a-lambda.tex) · [Review](../reviews/functions-paper.md) · [Full statement](../research/claims/C013.md)

Start here for the exact test after substitution and the case of disjoint domain and result sorts. The example on page 1 separates the printed rule from the historical question. Page 4 shows why the application proof can ask twice for a reduct of the same function. The Lean links are pinned to ce97d0f.

## One open call tests cofinality

[Four-page PDF](../output/pdf/one-open-call.pdf) · [LaTeX](one-open-call.tex) · [Review](../reviews/probe-paper.md)

Theorem 1 tests whether a relation on raw terms can follow any β reduction, possibly by reducing further. Theorem 2 realizes the test with a typed example. Theorem 3 isolates the product formation step still needed for historical EP. The PDF links to revision 619d73a.

## One test for expansion postponement

[Four-page PDF](../output/pdf/parallel-development.pdf) · [LaTeX](parallel-development.tex) · [Review](../reviews/parallel-paper.md)

Theorem 1 gives an exact test for historical EP using one complete development of an abstraction. Theorem 2 shows that a type can require arbitrarily many rounds even when the term only needs one. The unrestricted test remains open. This paper links to revision 609de5b.

## One codomain for two premises

[Four-page PDF](../output/pdf/one-codomain.pdf) · [LaTeX](one-codomain.tex)

This note proves a local characterization and separates the printed replacement from historical EP. The unrestricted condition remains open here. The PDF links to proof revision be88607.
