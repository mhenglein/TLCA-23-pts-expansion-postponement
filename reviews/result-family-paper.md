# Review of Substitution at a reduced type

13 December 2026 · [Issue 63 and public verification](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/63) · [Reading copy](../output/pdf/result-family.pdf) · [Editable LaTeX](../paper/result-family.tex) · [Proof review](result-family.md)

## Claims

The paper presents [C043](../research/claims/C043.md). It proves retyping of an unchanged substitution and of a body under a new sorted declaration, subject to the condition on **all** ordinary lists. It compares System F and the one-sort diagonal system on the same dependent product. It uses [C029](../research/claims/C029.md) only to explain the remaining question. The distinction between the printed and historical rules follows [the original and Pollack and Poll](../sources/README.md#which-way-does-the-arrow-go).

## Clean build

Using a Git archive of [3e8f02d](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/3e8f02dcc704cbf543f72c619a077861a3efc149), moved all old PDFs outside the build tree. Ran Python 3.12.5 and Tectonic 0.17.0 with the existing [builder](../paper/compile.py), one process and a 120-second limit.

```sh
python3.12 paper/compile.py result-family
```

The result is identical to the committed PDF, 60,319 bytes. SHA-256 is `56905a08ebc205474070a016f87d90585cf9827e95baac72db974e82e7e18aaa`. The first eleven paper pairs, style, builder and proofs are unchanged from [ccd4855](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/ccd4855483fbd28bb8c17783fb435a2985471681). Their prior [build checks](component-paper.md#clean-build-and-inspection) and the [clean proof replay](result-family.md#reproduction) apply.

Inspected all four rendered pages, formulas, links, margins and running text. All 13 fonts are embedded and subset with Unicode maps. Checked all 17 link rectangles, including 14 Lean references at [b6ec501](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/b6ec5012bf4d885df82b6017221f18e70668f49b). All ten distinct target files returned HTTP 200.

## Fresh reconstruction

The reader started from the rendered sheet, the problem statement and the paper before any Lean or earlier reviews. They accepted the conditional scope and the page 1 substitution. They objected that the negative example would require a rule with both inputs □ in System F. That calculation is correct for System F. Page 4 of the [first draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/460984b9bfe3d6ffa11b3bbfbec3f08dfe11b34e/paper/result-family.tex) had switched back to the one-sort system. To make the change unambiguous, the text now repeats ★:★ and (★,★,★) on page 4. There ★ → ★ has sort ★ and g's declaration and argument are valid. The [positive example](../formal/FrontierResearch/FamilyTest.lean#L117-L140) and [negative example](../formal/FrontierResearch/FamilyTest.lean#L89-L115) use different tables.

The reader also requested explicit map judgments, transport, projection, the abstraction derivation and more precise prior credit. The revision spells out the image and sorting judgments and distinguishes Poll's hypothesis from Barthe's abstraction premise. [Transport and projection](../formal/FrontierResearch/ResultFamily.lean#L34-L70) had already been proved. Page 3 details the change of context when the domain reduces.

On a second reading they accepted the example and the expanded map and abstraction arguments. They requested side-by-side rules, a reminder of which variables the level counts, and the exact statement refuted by the fresh-variable example. The final text gives the two inferences, names the newest variables and specifies why shifts alone are insufficient.

## Comparison with the source and Lean

An independent reader checked the conclusions and levels against the [two theorem statements](../formal/FrontierResearch/FamilySubst.lean#L78-L102), the list definition, all three application cases, the induction at a lambda and the examples. They confirmed that the typing of the incoming argument needs no R sort for X, while the separate declaration change requires one. They confirmed the rule directions and prior-work limits. We clarified what the empty and one-argument lists return in the example, updated the PDF hash after layout changes and kept the warning about Poll's proof. The first layout of the two inferences had a brace font without a Unicode map. Text headings resolved it.

The source reviewer read back the final paired rules, level sentence, example and historical attribution in 3e8f02d. No substantive objection remained. They noted that the Gutiérrez–Ruiz and Villatoro comparisons are in the linked notes. We also keep both at the top of the main README.
