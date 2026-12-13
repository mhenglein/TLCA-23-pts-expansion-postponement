# Review of Odd walks and expansion postponement

13 December 2026 · [Issue 70](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/70) · [Draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/58cf9a746a05573cc3671a4cf592fd913e7c3fb3) · [Revised article](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/64f40dd99181279ae23a8d46bd2e78a94d6a06cf) · [Prior proof review](inert-model.md)

## Reading without Lean

A fresh reader began with the rendered [TLCA sheet](https://tlca.di.unito.it/opltlca/problem23.pdf) and the draft article. They used no Lean files or previous reviews. They reconstructed the different arrows and verified the four-sort example. The type H has two sorts, the loop at ★ reaches only the two inactive sorts ★ and □, and the application cannot receive the target in R. They objected to four compressed arguments. I made the following changes.

1. Lemma 3 now builds the finite table by induction. Any witness in the smaller table survives in the full specification. Both R premises lift exactly.
2. Section 3 and Appendix A now state the typing conditions on the substitution, the product and the argument. There is no assumption that an arbitrary node subject has a typing. Subject conversion in the model uses handling. The future identity for the two substitutions follows on variables and extends to binders.
3. Lemma 2 separates the model on already valid R contexts from inference on D. It recovers the unchanged context by induction, using exact sort premises at start and weakening.
4. Lemmas 4 and 5 quantify over both representatives and all paths, define the comparison by finite trees and give the two strict-refinement inclusions. The equality case permits opposite paths to one sort outside the chosen component.

On rereading [64f40dd](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/64f40dd99181279ae23a8d46bd2e78a94d6a06cf), the reader accepted the added context and finite-support arguments. They raised three further points addressed in [d4c167c](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d4c167ce919b3dd93e1cc5eb8ce7eca54721560a).

- A non-neutral head and a handled argument do not give an application lemma for free. [Nodes](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/0a65950090c1bc82af386dcdef580ebc0370f063/formal/FrontierResearch/InertModel/Relation.lean#L9-L13) are unrestricted triples. The [call and test](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/0a65950090c1bc82af386dcdef580ebc0370f063/formal/FrontierResearch/InertModel/Relation.lean#L34-L57) allow a result outside the basic conditions. A failed test can use exactly such a result. Membership at a fixed point supplies the needed implication. No head-application assumption was added.
- A node convertible to a sort with no axiom admits no product call. A gap always has a witnessing call, so every gap is marked.
- Substitution acts by induction on the height of an existing comparison tree. The syntax induction at an application uses only the function subterm. It never recurses on a reduct.

The reader also suggested deriving an R sorting of the old assigned type by subject reduction. We do not assume such a principle. Historical expansion needs the R sorting of the requested type, exactly as shown in the theorem.

The mathematical reader checked the changed passages at d4c167c and reported no remaining mathematical objection. They suggested repeating the definition of a raw node at the call, the witness argument and the domain conventions. The article states these in Sections 2 and 3. The upper bound U is a subset of the universe of raw triples.

## Independent comparison with Lean

A separate reader checked the [rules](../formal/FrontierResearch/Rules.lean#L69-L99), paths, activity, reachability, [theorem](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/0a65950090c1bc82af386dcdef580ebc0370f063/formal/FrontierResearch/InertModel/Quiet.lean#L12-L53), finite support, [controls](../formal/FrontierResearch/InertModel/Example.lean#L56-L105) and audit. The historical final judgment sorts the requested T and requires T ↠ B. Both premises use R. The reader described this as matching the print. I disagree with that part of the report. I checked the rendered sheet again with the conclusion held fixed. It sorts the old B and requires B ↠ T. The independent mathematical reading and the [primary sources](../sources/README.md#which-way-does-the-arrow-go) support this distinction. The revised theorem labels its historical orientation explicitly.

The reader also noted outdated status records at the proof snapshot. Those updates were already on the [first-round main revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/05d4eb44784d489268a6fe305734ee756eb157eb). I narrowed the example's conclusion to the impossibility of this particular target and added the related-work section. The theorem is conditional. The diagonal only refutes the graph hypothesis.

## Verification

The isolated build of [the source](../paper/odd-walk.tex) at d4c167c exactly matched [the ten-page PDF](../output/pdf/odd-walk.pdf). Both the [one-file command](../paper/README.md#build-the-papers) and the bounded sequential builder worked. I inspected the page renders, title, author, A4 dimensions, embedded fonts, text and link rectangles. The article has 35 distinct URI targets including 27 pinned repository files. The [other twelve articles](editions.md) also rebuilt byte for byte. Across all 76 pages the 344 distinct URI targets used 14 repository revisions and 12 outside destinations. The repository revisions are ancestors of 05d4eb4. The file, line and heading checks passed. Outside destinations returned HTTP 200 or 206. The referenced PDF pages and external Lean range were present.

No Lean, test or verification input changed. The [formal run](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/actions/runs/49147646611) on 05d4eb4 audited 1,173 declarations and replayed 180 modules. See [issue 70](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/70) for the combined main readback and check results.
