# Reading the two contraction rules

14 December 2026 · [Article](../output/pdf/retained-arguments.pdf) · [Source](../paper/retained-arguments.tex) · [C074](../research/claims/C074.md) · [Issue 106](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/106)

## Scope of verification

The accepted input is [main e04aa3225bee9344e29e4b3ea2a16372892e5227](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/e04aa3225bee9344e29e4b3ea2a16372892e5227). Its [independent proof review](delayed-trees.md) and [formal CI](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/actions/runs/49200035976) cover Lean 4.33.1, 2,190 exact axiom checks and fresh replay of 349 local modules. This article changes no formal input.

| Paper | Lean at the proof revision |
| --- | --- |
| Theorem 1 | [Chain.move and Chain.substitute](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/e04aa3225bee9344e29e4b3ea2a16372892e5227/formal/FrontierResearch/DelayedTreeChain.lean#L54-L71) |
| Lemma 2 | [Reduction](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/e04aa3225bee9344e29e4b3ea2a16372892e5227/formal/FrontierResearch/DelayedTree.lean#L68-L80) and [substitution](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/e04aa3225bee9344e29e4b3ea2a16372892e5227/formal/FrontierResearch/DelayedTreeProjection.lean#L9-L141) |
| Lemma 3 | [Projection with changing images for a parallel round and projection with fixed images for a path](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/e04aa3225bee9344e29e4b3ea2a16372892e5227/formal/FrontierResearch/DelayedTreeProjection.lean#L162-L232) |
| Lemma 4 | [Typing with two auxiliary conclusions](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/e04aa3225bee9344e29e4b3ea2a16372892e5227/formal/FrontierResearch/DelayedTreeTyping.lean#L136-L259) |
| Lemma 5 | [Restoration of tree sortings](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/e04aa3225bee9344e29e4b3ea2a16372892e5227/formal/FrontierResearch/TypeChange.lean#L32-L51) |
| Proposition 6 | [The two equivalences](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/e04aa3225bee9344e29e4b3ea2a16372892e5227/formal/FrontierResearch/DelayedTreeChain.lean#L122-L157) and [the positive control](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/e04aa3225bee9344e29e4b3ea2a16372892e5227/formal/FrontierResearch/DelayedTreeControl.lean#L146-L223) |

The path version of Lemma 3 with changing images follows by one identity parallel round with the image reductions and then ordinary projection. The Lean file proves those ingredients separately. The [formal examples](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/e04aa3225bee9344e29e4b3ea2a16372892e5227/formal/FrontierResearch/DelayedTreeControl.lean#L8-L89) include both paths, the sorting of the nested source, substitution, the new variable's loss of its former assignment and exclusion of direct tree replacement. The page 2 calculation with an additional q and an enclosing lambda is a written consequence. It has no separate named Lean example.

The text cites [the prior five-node criterion](../research/claims/C068.md) and its two-product lemma for the unrestricted inputs of Proposition 6. It proves that the two exclusions can be added. The example with the open variable satisfies both exclusions and succeeds. Neither the universal nor the one-sort criterion is thereby decided.

## Independent reading

A fresh Codex reader used the original sheet, the problem record and the draft without opening Lean or earlier reviews. The reader accepted the restricted scope, the example with q and the corrected fixed condition. Five points needed more explanation.

- Page 2 now says precisely where q has only one type, in R under that prefix.
- Page 3 supplies both substitutions, the new map and the obligations at the added variable. Its projection display gives the two transformed children and the lambda inversion before the output contraction.
- Page 4 feeds each new typing to the next declaration change and concatenates the resulting assignment steps.
- Page 5 proves recovery for a tree in any R-valid context by generation and induction. No uniqueness of sorts is assumed.
- The weakening argument on page 5 covers lookup membership, unchanged witnesses and the treatment of the fresh parameter in each map.

The reader used historical wording in describing the sheet. To check the distinction the lead matched the live PDF with the [source digest](../sources/sha256.txt) and enlarged the display. In particular, the [printed rule](../sources/README.md#which-way-does-the-arrow-go) checks the old type B and reduces B to A. The historical expansion on page 6 checks A and reduces A to B. These give different replacement problems.

The mathematical reader's second pass accepted those changes and asked how the proof moves between two contexts in Lemma 5. A weakening alone cannot move a general derivation between unrelated contexts. We kept the stronger statement. The new proof reconstructs the closed tree, starting each axiom in the empty context. Induction allows different source and target contexts at every child. The induction in Lemma 3 now also states which competing steps may vary. The reader accepted the repair. For the suggested clarification, the domain induction supplies an R sort for A in Δ. Thus Δ,x:A is R-valid by the definition on page 3 before invoking the body induction.

A different Codex reader compared [the initial article](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/55f8717f053441af712b6c86a14699dced554fae) with the formal declarations. They confirmed the main quantifiers, the two rules, the substitution and projection arguments, the changed assignment in a chain, the two different tests and the open example. They asked for a distinction between a raw product reduct and a permitted step. The last page now shows the actual product, explains why it is not a tree, and allows an arbitrary **finite** prefix.

The source reader checked the [revised text](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/206b180d4da5efff9bc528516ae6a9d34b496bb9) against the proof. They confirmed Lemma 5 with an unrelated valid target, the three instantiations of the substitution lemma, parallel projection with image reductions, the finite declaration induction and the distinction between the two reduction relations. Neither reader has an outstanding mathematical objection to this restricted result.

## A boundary in the definition

The first draft described a fixed term as closed and beta normal. This is sufficient, but [Fixed](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/e04aa3225bee9344e29e4b3ea2a16372892e5227/formal/FrontierResearch/DelayedTree.lean#L33-L40) states two invariances. Every substitution and every reduction must leave the term unchanged. A contraction can reproduce its own input. For the raw term on page 2 the only redex in D₀ D₀ contracts back to D₀ D₀. The final definition includes this case. We use only the lack of a *distinct* reduct. No typing of the self-application is claimed.

## Next question

The two checks of the [open example](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83#issuecomment-7686014490) concern a possible extension. The section on compatibility applies to the present relation. An extension covering open v must revisit substitution and lifting under a binder. [C011](../research/claims/C011.md) explains the effect of imposing unrestricted substitution closure. The alternative with a new sort needs an interpretation under binders and a valid target containing v. Neither suggestion is part of the article's theorem.

## Clean build

A fresh clone of [206b180](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/206b180d4da5efff9bc528516ae6a9d34b496bb9) reproduced the PDF byte for byte. From the project root run `python3.12 paper/compile.py retained-arguments`. Tectonic 0.17.0 with one worker, one rerun and a fixed epoch also produced the matching PDF in a separate directory containing just the LaTeX file. The command is in the source header.

All six A4 pages were rendered and inspected. The article uses 11 pt Latin Modern and 3 cm margins. All fonts are embedded. The first build caught a line in the Lean section extending into the margin. The revised text compiled with no warnings, missing characters or overfull boxes. All link rectangles lie on the page. All 17 pinned links have valid targets at the linked revision and the corresponding files matched public GitHub bytes. The DOI resolved with HTTP 200. The original problem PDF answered a range request with HTTP 206.

| File | SHA-256 |
| --- | --- |
| retained-arguments.tex | `7930794f03986e7800141c1923c443280fabcd4399130068015f1495df683564` |
| retained-arguments.pdf | `ddf8d582e1601b293af261d4b05d7800b6b1234b4b3dd90761e95c4a57f23c1c` |

[Release evidence](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/106) covers the clean checkout, commit, public copies and GitHub checks.
