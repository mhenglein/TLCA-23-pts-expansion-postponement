# Working papers on expansion postponement

[Read the counterexample paper](../output/pdf/paired-return.pdf) · [Edit the LaTeX](paired-return.tex) · [Paper review](../reviews/paired-return-paper.md) · [Prior work](../notes/paired-return-prior-work.md) · [All papers](../docs/research-guide.md#working-papers)

**The unrestricted historical problem under the traditional abstraction rule is settled negatively by the counterexample paper below (revised 17 December 2026).** The other 26 papers predate the counterexample. The [source notes](../sources/README.md#which-way-does-the-arrow-go) distinguish Pollack and Poll's question from the printed TLCA arrow. Each paper links to the proof revision for its results. The earlier reviews refer to the original pagination. See the [comparison of the twelve earlier papers](../reviews/editions.md). For the first ten LaTeX editions see [issue 55](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/55) and [publication checks](../reviews/publication.md).

## Build the papers

From the repository root, with Python 3.12 and Tectonic 0.17.0 on PATH, run

```sh
python3.12 paper/compile.py
```

Add a stem such as `signed-rules` to rebuild one paper. The [build script](compile.py) processes one paper at a time, sets a fixed source date, limits each process to 120 seconds and writes to [output/pdf](../output/pdf/). Tectonic fetches its LaTeX packages on first use. The checked bundle digest is `6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c`. A cold download that times out can resume on the next run.

Each article contains its own preamble and references. None requires a local style, bibliography or figure. To build one article outside the repository, save its TeX file in an empty directory and run the command in its first two lines. For example

```sh
SOURCE_DATE_EPOCH=1797120000 RAYON_NUM_THREADS=1 tectonic --reruns 1 odd-walk.tex
```

This writes the matching PDF beside the source. The [earlier shared style](tlca23.sty) is retained for historical reproductions. For the separate proof check see [the Lean guide](../formal/README.md).

Edit the LaTeX and publish the matching PDF for every paper update. The older ReportLab scripts remain for the earlier review records. Those scripts used ReportLab 4.4.9 with the macOS supplemental STIX Two Text and Arial fonts. Their output now goes to ignored `work/reportlab/` to protect the published PDFs.

## A Counterexample to Historical Expansion Postponement in Pure Type Systems

[18-page PDF](../output/pdf/paired-return.pdf) · [LaTeX](paired-return.tex) · [Paper review](../reviews/paired-return-paper.md) · [Prior work](../notes/paired-return-prior-work.md) · [Proof note](../notes/2026-12-16-independent-test-of-the-paired-return.md) · [Shorter witness](../notes/paired-return-short.md)

Self-contained exposition of the paired-return counterexample in $\lambda\star$ (`★ : ★`, `(★, ★, ★)`): closed terms $M_0, M, Z$ with $\emptyset\vdash_D M_0:\star$, $M_0\twoheadrightarrow M$ in six steps, $\emptyset\vdash_D Z:M$, and no reduction-only type for any $\beta$-reduct of $M$ or $Z$. Includes full paper proofs of ordinary typing and strict proof-tree size descent, related work and priority limits, and a theorem-to-Lean crosswalk pinned to `7f47417`. Rebuild with `python3.12 paper/compile.py paired-return` (or the standalone Tectonic command in lines 1–2 of `paired-return.tex`).

## Which lambda requests are unavoidable?

[Four pages and appendices A–F](../output/pdf/finite-plans.pdf) · [LaTeX](finite-plans.tex) · [Review](../reviews/finite-plans.md) · [C081](../research/claims/C081.md)

One request for each lambda gives a criterion for failure in each specification. Every possible plan must list a further member of the family. Page 4 tests the weaker condition of just one such plan. Appendix A gives the loop and [Appendix B](../research/claims/C082.md) follows variable dependencies. [Checks for Appendix B](../reviews/request-support.md). [Appendix C](../research/claims/C083.md) allows nested lambdas and local variables under explicit conditions. [Checks for Appendix C](../reviews/local-bodies.md). [Appendix D](../research/claims/C084.md) follows a specific failed body assignment. [Checks for Appendix D](../reviews/failed-return.md). [Appendix E](../research/claims/C085.md) isolates a normal lambda application and two failures without a normal form. [Checks for Appendix E](../reviews/lambda-input.md). [Appendix F](../research/claims/C086.md) handles an identity at a sort. [Checks for Appendix F](../reviews/literal-identity.md). Rebuild with `python3.12 paper/compile.py finite-plans`.

## Testing substitution with five nodes

[Four pages and Appendix A](../output/pdf/sorted-body.pdf) · [LaTeX](sorted-body.tex) · [Review](../reviews/sorted-body.md) · [C079](../research/claims/C079.md)

One test characterizes substitution for every body when the domain cannot reduce to a product. Each permitted change of context must keep that restriction. The universal question already arises with a fixed normal argument and one root contraction. [Appendix A](../research/claims/C080.md) shows what happens when the identity function exposes a product. See the [appendix review](../reviews/identity-map.md). Rebuild with `python3.12 paper/compile.py sorted-body`.

## Changing a function type under a binder

[Four pages and three appendices](../output/pdf/tracked-applications.pdf) · [LaTeX](tracked-applications.tex) · [Review](../reviews/tracked-applications.md) · [C076](../research/claims/C076.md) · [C077](../research/claims/C077.md)

Substituting a variable is a renaming. Appendix A covers a literal sort and more general arguments. Appendix B shows how a closed normal lambda defeats the stronger assignment test while allowing a final expansion. Appendix C gives an [exact test for arguments typed at a sort](../research/claims/C078.md). [Independent readings and checks](../reviews/argument-criterion.md). Rebuild with `python3.12 paper/compile.py tracked-applications`.

## When a reduced argument has the required type

[Four pages and two appendices](../output/pdf/reduced-argument.pdf) · [LaTeX](reduced-argument.tex) · [Review](../reviews/reduced-argument.md) · [Claim and scope](../research/claims/C075.md)

The first example needs a beta step on the argument. A second example isolates the point at which an earlier variable can receive an arbitrary term. Rebuild with `python3.12 paper/compile.py reduced-argument`.

## Two contraction rules for reduction-only typing

[Four pages and two appendices](../output/pdf/retained-arguments.pdf) · [LaTeX](retained-arguments.tex) · [Review](../reviews/retained-arguments.md) · [Claim and scope](../research/claims/C074.md)

The worked example keeps an argument in function position. Another argument can be skipped because its use reduces to a sort after substitution. The last page gives a case missed by both rules. Rebuild with `python3.12 paper/compile.py retained-arguments`.

## Substitution with one surviving argument

[Four pages and three appendices](../output/pdf/one-survivor.pdf) · [LaTeX](one-survivor.tex) · [Review](../reviews/one-survivor.md) · [Claim and scope](../research/claims/C073.md)

A generic reduction to h z identifies one surviving copy of the supplied argument. The old product premise gives a typing of that copy. The article explains the domain assumption and gives a counterexample to keeping all copies equal. Rebuild with `python3.12 paper/compile.py one-survivor`.

## A seven-node assignment and expansion postponement

[Four pages](../output/pdf/seven-nodes.pdf) · [LaTeX](seven-nodes.tex) · [Review](../reviews/seven-nodes.md) · [Identity](../research/claims/C070.md) · [Unique assignment](../research/claims/C071.md) · [Limit of the substitution method](../research/claims/C072.md)

An identity contraction and the sole assignment of a two-variable application give separate equivalent tests in Ω and ★. The lower bound on the size of an unsortable application assignment uses an additional hypothesis that holds in ★. Rebuild with `python3.12 paper/compile.py seven-nodes`.

## A five-node test for expansion postponement

[Four pages](../output/pdf/five-nodes.pdf) · [LaTeX](five-nodes.tex) · [Paper review](../reviews/five-nodes.md) · [Claim](../research/claims/C068.md) · [Lean](../formal/FrontierResearch/SortArgumentFixed.lean#L32-L66)

A single normal term tests the historical question in a fixed system. The one-sort case gives a separate conditional minimum. The paper also proves a sufficient condition on the declaration and a restricted result for the exact final rule. Rebuild with `python3.12 paper/compile.py five-nodes`.

## Three typed corners and expansion postponement

[Four pages](../output/pdf/three-corners.pdf) · [LaTeX](three-corners.tex) · [Paper review](../reviews/three-corners.md) · [Claim](../research/claims/C066.md) · [Lean](../formal/FrontierResearch/TypedDiamondTest.lean#L85-L108)

The same closed sort on a term and two of its one-step reducts suffices for a universal test. An R typing of any common reduct is the open condition. Build with `python3.12 paper/compile.py three-corners`.

## Testing expansion postponement with a closed identity

[Four pages](../output/pdf/closed-identity.pdf) · [LaTeX](closed-identity.tex) · [Paper review](../reviews/identity-paper.md) · [Claim](../research/claims/C064.md) · [Lean](../formal/FrontierResearch/ClosedIdentityTest.lean#L62-L69)

A fixed application with two varying annotations tests the historical question after its first root contraction. Build with `python3.12 paper/compile.py closed-identity`. The result is an equivalence. The test remains open.

## One declaration suffices to test expansion postponement

[Four pages](../output/pdf/one-declaration.pdf) · [LaTeX](one-declaration.tex) · [Paper review](../reviews/one-declaration.md) · [Full claim](../research/claims/C062.md) · [Lean](../formal/FrontierResearch/SingletonTest.lean#L144-L162)

A fixed three-node term in a context with one variable suffices in an extension of Θ by two sorts. This leaves the declaration unbounded and the universal question open. Build just this paper with `python3.12 paper/compile.py one-declaration`.

## Expansion postponement in one fixed specification

[Four pages](../output/pdf/normal-domains.pdf) · [LaTeX](normal-domains.tex) · [Paper review](../reviews/normal-domains-paper.md) · [Full claim](../research/claims/C051.md) · [Lean](../formal/FrontierResearch/DomainTable.lean#L81-L123)

A new domain can be normal while transferring each possible sort to the original domain. This suffices to prove four equivalent tests in a fixed specification with certain product rules. Build just this paper with `python3.12 paper/compile.py normal-domains`.

## Active sorts and product results

[Four pages](../output/pdf/active-results.pdf) · [LaTeX](active-results.tex) · [Paper review](../reviews/active-results.md) · [Proof](../research/claims/C048.md) · [Lean](../formal/FrontierResearch/InertModel/Quiet.lean#L24-L58)

An odd closed walk must reach a sort that is both active and a product result for historical postponement to fail. The proof compares distinct representatives and uses the earlier article’s comparison induction. The five-sort example needs the final expansion.

## Odd walks and expansion postponement

[Ten pages](../output/pdf/odd-walk.pdf) · [LaTeX](odd-walk.tex) · [Paper review](../reviews/odd-walk-paper.md) · [Proof](../research/claims/C045.md) · [Lean](../formal/FrontierResearch/InertModel/Quiet.lean#L72-L77)

Read the first four sections for the graph condition, a worked example needing the final expansion and the central proof. Three appendices give the candidate, comparison and substitution arguments. The theorem allows several typings for one term. It leaves the one-sort diagonal open. Proof links use 3734892.

## Substitution at a reduced type

[5-page PDF](../output/pdf/result-family.pdf) · [LaTeX](result-family.tex) · [Paper review](../reviews/result-family-paper.md) · [Proof](../research/claims/C043.md) · [Lean](../formal/FrontierResearch/FamilySubst.lean#L78-L102)

This note treats exact substitution and a change of declaration at a type whose results after ordinary arguments all have lambda-free reducts. The supplied argument needs no independent sorting of its assigned type. The proof keeps track of the variable added by each binder. Compare the same dependent product in System F and a one-sort system. Links to the proof use b6ec501.

## Where an odd return must go

[5-page PDF](../output/pdf/component.pdf) · [LaTeX](component.tex) · [Paper review](../reviews/component-paper.md) · [Proof](../research/claims/C041.md) · [Lean](../formal/FrontierResearch/Component.lean#L41-L75)

One group of mutually reachable sorts must contain both an odd return and a sort meeting one of two rule conditions. This extends the [earlier parity result](../output/pdf/signed-rules.pdf). The proof uses the argument classes and comparison from that paper. The new calculation shows exactly when substituting a type argument can break the proof. The links point to fe440a7.

## Closed walks in the product rules

[7-page PDF](../output/pdf/signed-rules.pdf) · [LaTeX](signed-rules.tex) · [Paper review](../reviews/signed-paper.md) · [Proof](../research/claims/C036.md) · [Lean theorems](../formal/FrontierResearch/SignedRules.lean#L20-L73)

From the result sort of a product rule, move to either input. If every return to the starting sort uses an even number of moves to the domain, historical expansion postponement holds. This works for individual derivations as well as whole systems. Appendix A separates the printed direction and checks the converse on simple types. Appendices B and C prove the substitution property. Proof links use 85304bd.

## Alternating product rules

[6-page PDF](../output/pdf/alternating-products.pdf) · [LaTeX](alternating-products.tex) · [Paper review](../reviews/alternating-paper.md) · [Proof](../research/claims/C034.md) · [Lean theorem](../formal/FrontierResearch/RuleColour.lean#L76)

Historical expansion postponement holds with arbitrary axioms when each product has the colour of its codomain and the opposite colour to its domain. The worked example uses both colours on the same type. The diagonal rule is outside the theorem. Proof links use 45a9809.

## One unused binder

[7-page PDF](../output/pdf/one-unused-binder.pdf) · [LaTeX](one-unused-binder.tex) · [Paper review](../reviews/constant-paper.md) · [Root test](../research/claims/C025.md) · [Fixed system](../research/claims/C024.md)

The first argument of K is enough to test historical EP. The example shows why the assigned type must be allowed to reduce. Section 4 gives a fixed system and the version testing a closed term. The preservation test remains open. Proof links use 06149d4.

## One application of two variables

[6-page PDF](../output/pdf/two-variables.pdf) · [LaTeX](two-variables.tex) · [Review](../reviews/pair-paper.md) · [Full argument](../research/claims/C019.md)

A test of all specifications asks for any well-formed result of f x for independently declared variables. The paper gives both implications and shows where one extra sort is used. The test remains open. Lean links use af1236f.

## Keeping the codomain under the binder

[5-page PDF](../output/pdf/stored-codomain.pdf) · [LaTeX](stored-codomain.tex) · [Review](../reviews/marks-paper.md) · [Full argument](../research/claims/C017.md)

Start here for historical EP from strong normalization of the binary marked calculus. The corollary for ordinary weak normalization uses a cited external theorem. The Lean links use f7f6de3.

## When one sort suffices

[5-page PDF](../output/pdf/one-sort.pdf) · [LaTeX](one-sort.tex) · [Review](../reviews/sorts-paper.md)

Start here for the equivalences with ★:★ and the limit of restoring exact types. The underlying one-sort question remains open. The Lean links use fbe378b.

## Passing one lambda to another

[8-page PDF](../output/pdf/passing-a-lambda.pdf) · [LaTeX](passing-a-lambda.tex) · [Review](../reviews/functions-paper.md) · [Full statement](../research/claims/C013.md)

Start here for the exact test after substitution and the case of disjoint domain and result sorts. The example in Section 1 separates the printed rule from the historical question. Section 4 shows why the application proof can ask twice for a reduct of the same function. The Lean links are pinned to ce97d0f.

## One open call tests cofinality

[4-page PDF](../output/pdf/one-open-call.pdf) · [LaTeX](one-open-call.tex) · [Review](../reviews/probe-paper.md)

Theorem 1 tests whether a relation on raw terms can follow any β reduction, possibly by reducing further. Theorem 2 realizes the test with a typed example. Theorem 3 isolates the product formation step still needed for historical EP. The PDF links to revision 619d73a.

## One test for expansion postponement

[4-page PDF](../output/pdf/parallel-development.pdf) · [LaTeX](parallel-development.tex) · [Review](../reviews/parallel-paper.md)

Theorem 1 gives an exact test for historical EP using one complete development of an abstraction. Theorem 2 shows that a type can require arbitrarily many rounds even when the term only needs one. The unrestricted test remains open. This paper links to revision 609de5b.

## One codomain for two premises

[4-page PDF](../output/pdf/one-codomain.pdf) · [LaTeX](one-codomain.tex)

This note proves a local characterization and separates the printed replacement from historical EP. The unrestricted condition remains open here. The PDF links to proof revision be88607.
