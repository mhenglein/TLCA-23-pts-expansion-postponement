# Review of Expansion postponement in one fixed specification

13 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/84) · [PDF](../output/pdf/normal-domains.pdf) · [Source](../paper/normal-domains.tex) · [C051](../research/claims/C051.md)

## Reconstruction before Lean

The fresh mathematical reader compared the printed TLCA sheet, the [problem](../research/problem.md), the article and cited ordinary records before reading any Lean or prior review. The reader reconstructed the conditional proof via local abstraction repair, the normal domain, the forced result of a variable call and binder movement. They agreed on the printed and historical directions but judged the first draft incomplete. We retain that verdict on the first draft.

* The revised first page quantifies the contexts and terms, specifies compatible reduction under binders and gives the arrow convention.
* The reader asked why a variable declared at a sort can be created, why product inversion survives weakening and what thinning guarantees. Page 2 states the lowering operation, derives the outgoing axiom separately for variables and applications, and follows the two old product premises through independent target extensions.
* Page 3 distinguishes formation of the test from the recovered product rule, factors every answer through the normal tag, then identifies which declarations can be removed at each step.
* The reader suggested joining V and E once more and using the join's R sorting. We checked the actual [local criterion](../formal/FrontierResearch/Repair.lean#L16-L19) and rejected this change. The input includes a path from the intended body type to the provisional one. The output requires **conversion** of V and E. It follows from V ≡ U ↠ E. No preservation of R sortings along arbitrary reductions is known. A later raw join of assigned types in [C002](../research/claims/C002.md) needs no such premise.
* Page 4 distinguishes the fixed-system implication [Call ⇒ H](../formal/FrontierResearch/HeadCall.lean#L56-L62) from a converse relying on the column. It states the inert-sort and R-validity hypotheses and why any reached product lies below the direct contractum.

The separate [source-to-Lean reading](normal-domain.md) checked the declarations. The lead checked the revisions against those declarations. The paper uses prior local repair, exposure and direct-call implications by citation. There is no unrestricted result and no claim that a particular table fails EP.

## Article checks

Tectonic 0.17.0, one thread, 120-second build limit. Ran `python3.12 paper/compile.py normal-domains`. In an empty directory with only the standalone source, the command in its first lines reproduced the PDF byte for byte. All four pages were inspected after rendering. Checked A4, 11pt Latin Modern, 3 cm margins, embedded fonts, text extraction, equation placement, numbered statements, references and link bounds. The 21 distinct targets returned HTTP 200. Checked all 19 pinned destinations including line ranges against [a9daaa6](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/a9daaa6ce2aa062c7f44db8d067e3ed29b484de1). The initial invalid end line in the reference to Principal was corrected. No changes to the 14 previous pairs or to the proof.

| File | SHA-256 |
|---|---|
| normal-domains.tex | a1e8ff43581a1013eaef46107bc4d90f4d96b1bddcf41b7d6457a0c64ec19a70 |
| normal-domains.pdf | 38e612a3dbbb8e70ac7e616cc44fec424c175842a03d2b9758af2c5e92295a1c |
