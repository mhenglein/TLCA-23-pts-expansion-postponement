# Review of Substitution with one surviving argument

14 December 2026 · [Issue 104](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/104) · [Paper with three appendices](../output/pdf/one-survivor.pdf) · [Editable source](../paper/one-survivor.tex) · [C073](../research/claims/C073.md) · [Exact proof and verification](marked-stop.md)

## Independent readings

The first reader started from the original problem and the paper without reading Lean or the earlier reviews. They reconstructed the projection and the two-copy objection, but rejected the first draft as insufficiently explicit. They read the historical final rule as a mistaken transcription of the printed one. The earlier distinction between those targets is deliberate. A fresh read of the [sheet](https://tlca.di.unito.it/opltlca/problem23.pdf) confirmed the old type B in both displayed premises. [Pollack’s Table 6 and Poll’s Problem 5](../sources/README.md#which-way-does-the-arrow-go) motivate the other formulation. Appendix A now displays both side by side at a common target. The literal counterexample is [C001](../research/claims/C001.md).

The reader also requested the hypotheses and proof of reflection, the domain condition under maps, formation and strengthening, and the scope of fresh variables in the boundary contraction. These requests identified missing explanations in the first edition of the draft. The new appendices give the rule comparison and inversion facts, separate typing from free-variable support in strengthening, and derive reflection with a saved domain induction. Page 2 defines the replacement relation including binder annotations and the choice of argument. Page 3 spells out the join used for typing the head.

A separate reader compared the article with the Lean sources. They confirmed the two theorem conclusions, the alternatives in End, the raw projection and the example shapes. They flagged the presentation of contexts, the domain after substitution, the exact strength of occurrence inversion, the meaning of a single step, and the control statements.

- The paper writes the newest declaration on the right. Lean puts it at index zero. The theorem names a variable of the context. Lean allows an arbitrary index.
- Only newer variables can have nonvariable images in transport of a pair. Thus C undergoes a variable renaming, including under any number of local binders. In the typing induction the images instead have R typings at related assignments. The older-variable restriction and the ordinary domain premise under a product are essential.
- The [occurrence proof](../formal/FrontierResearch/MarkedStopRead.lean#L41-L50) alone gives some assignment. The paper now distinguishes it from [reflection](../formal/FrontierResearch/MarkedStopRead.lean#L70-L80) and [recovery at the domain](../formal/FrontierResearch/MarkedStopDomain.lean#L105-L119).
- The [two-copy control](../formal/FrontierResearch/MarkedStopControl.lean#L108-L127) asserts an R sorting of the endpoint. The revised article only uses this sorting. The [function example](../formal/FrontierResearch/MarkedStopControl.lean#L55-L77) also checks the product condition. The case with an applied hole remains separate.

The mathematical reader accepted the comparison and literal counterexample on rereading. They still requested explicit scope, a quantified induction assertion, the two derived inferences and proofs for replacement under substitution, development under a noninjective renaming, and erasure. In response Theorem 1 names the free variables of C and the freshness conditions. The binder x can of course occur in b and B. Appendix C gives the requested details. Page 4 now names Z(z) itself in the unformalized example. The source reader accepted the substantive revisions on the six-page draft. The last revision names the combined recovery result, defines context erasure and connects the assignment relation to Tail explicitly.

On the final seven pages, the source reader matched the displayed substitution assertion with Images and replace, and both derived inferences with applyTail and replace. They confirmed the substitution and renaming lemmas and the pointwise erasure argument. No mathematical objection remained. Aσ denotes capture-avoiding substitution throughout.

The mathematical reader accepted the new witness and the scope, replacement and renaming changes, then raised a totality objection. A finite path to h z can discard a divergent argument. We agree on this fact. We reject the proposed inference that developing the argument once would loop. [Full development](../formal/FrontierResearch/Beta.lean#L158-L184) recurses on the original body and argument and returns their instance immediately. It never recurses on the instance. For D = λv:L.v v with L a variable, developing D D once returns D D. The same operation on (λq:L.h z) (D D) returns h z. The given finite path supplies the number of iterations via [the development bound](../formal/FrontierResearch/Delay.lean#L11-L20). We added the equation and this calculation to page 2. No normalization of all subterms is required.

The first reader then withdrew the totality objection and asked for an explicit definition of a parallel round. The final text defines this by congruence and the parallel beta clause, including annotations and fresh binders. The source reader independently checked the calculation, triangle and bound against Lean. There is no remaining mathematical objection from either reader to finite development. The proof does not establish normalization.

## The next application

The last paragraph of the article is an informal negative test. For Z(z) = h (z ★) and a = λr:★.★, contract the inner application of Z(a). Its result h ★ cannot equal G(a′) with a ↠ a′ and G(z) ↠ h (z ★). Indeed a is normal. Every such G must use z and therefore G(a) contains a lambda. The resulting h ★ can be typed for h:★ → ★. Only the attempted projection fails.

A separate mathematical observation from the [terminal discussion](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/75#issuecomment-7685002322) concerns the stronger safety test in ★. Require safety over every R-valid prefix ending in h:★ → ★ for Πz:(★ → ★).h (z ★). Starting with an R sorting T:★ and T ↠ U, add h and y:h T as in [C072](../research/claims/C072.md). Supply λr:★.U as the ordinary argument, with U weakened. Its call at ★ is convertible to U. Stop at h U and use y as inhabitant. Exactly the inversion and strengthening of C072 give a typable reduct of U. Applying this to the normal result of [C070](../research/claims/C070.md) gives one-sort EP. Conversely EP implies safety by [C069](../research/claims/C069.md). This observation is outside the Lean verification of C073. It addresses a stronger premise than Q041.

## Build and verification

The linked proof revision [acc25d0](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/acc25d0a609ad594bf92aa91336cb32c9dc66836) passed [formal CI](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/actions/runs/49194183542) with 2,130 exact axiom reports and fresh replay of 343 local modules. It passed [research CI](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/actions/runs/49194183516) separately. This publication changes no formal input.

Build one paper with `python3.12 paper/compile.py one-survivor`. A separate directory containing only the source produced a byte-identical PDF with Tectonic 0.17.0.

```sh
SOURCE_DATE_EPOCH=1797120000 RAYON_NUM_THREADS=1 tectonic --reruns 1 one-survivor.tex
```

The article uses the A4 layout with 11 pt Latin Modern and 3 cm margins. I inspected all seven pages. All fonts were embedded and all link rectangles stayed within the pages. The final log had no warnings, missing characters or overfull lines. A first draft reused a TeX command name and failed to compile. Renaming that local macro corrected the source. The 22 pinned targets matched the public Git tree and the line ranges were present. The two external targets returned HTTP 200.

| File | SHA-256 |
| --- | --- |
| one-survivor.tex | `208fafcd8d83206b76c819d14085ab1dc418f6c6e6eda6b245daade9b267fe90` |
| one-survivor.pdf | `9dcce02967646c8a25a7dbd9d3b1dced2c4720e99ee457be8229cb40f9ed5c58` |

[The release record](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/104) gives the clean reproduction, integrated SHA, GitHub checks and readback.
