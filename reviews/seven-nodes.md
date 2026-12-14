# Review of the seven-node assignment paper

14 December 2026 · [Issue 102](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/102) · [PDF](../output/pdf/seven-nodes.pdf) · [LaTeX](../paper/seven-nodes.tex) · [Checked Lean revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/66ae0bcad4e110bf0cf8c26499c973101f44e2f4) · [Replay](seven-checks.md)

## What the paper uses

The source comparison preserves the two arrows in [the original display](https://tlca.di.unito.it/opltlca/problem23.pdf) and the premise about the new type in [Poll's version](https://kar.kent.ac.uk/21695/). The substantive result concerns the historical rule. The article cites the [direct-call criterion](../research/claims/C029.md), [strengthening](../formal/FrontierResearch/Thin.lean#L116-L131) and the earlier [syntax lemma](../research/claims/C068.md#smaller-subjects-and-a-positive-class). It does not reprove all of these background results.

The lead traced the tests to [the identity](../formal/FrontierResearch/NormalIdentity.lean), [the literal product](../formal/FrontierResearch/NormalPair.lean), [both reductions to the five-node test](../formal/FrontierResearch/NormalPairTest.lean), and [ordinary stops](../formal/FrontierResearch/BareStopTest.lean). The count concerns one term. Contexts, assigned declarations and the annotation of the redex have no size bound. The earlier [five-node assignment](../research/claims/C047.md) uses additional rules.

## Independent readings

A fresh reader used the original TLCA sheet, project statement, state summary and article before Lean or earlier reviews. They reconstructed the two implications from the direct-call criterion. They recovered I and W from the same premise, used the identity at a reduced input, and removed the second checker by the constant function after inversion. They kept the printed and historical orientations separate. No counterexample to the equivalences emerged.

Their first reading found ambiguities in the count, the phrase “application assignment”, which earlier results are used, and the range of stops. In response the paper defines the assignment by its judgment, counts variable occurrences and assigns zero cost to binder names. It now states freshness, context validity, the strengthening hypothesis and exact substitution. It removes d before g and h, spells out the finite-list procedure including empty lists, and identifies which term in the example has sort e. We checked the revised passages against the count in [PairWitness](../formal/FrontierResearch/PairWitness/Minimal.lean#L9-L12), the [application lemma](../formal/FrontierResearch/NormalPairTest.lean#L65-L69) and the [list definition](../formal/FrontierResearch/BareResult.lean#L97-L102). The seven nodes are two applications, one lambda, k, g and two occurrences of e.

The separate source reader checked the de Bruijn shifts, the rules e:e and (p,e,e), formation in both systems, strengthening in Test 1 and the lifted exact substitution in Test 2. Their summary briefly described the fork as involving F. Its left side is the domain V of F, as the paper and [Input](../formal/FrontierResearch/NormalPair.lean#L33-L38) both specify. No common sort is assumed at the join. The reader verified that [recover](../formal/FrontierResearch/BareStopTest.lean#L13-L39) adds just one declaration after h and works for an arbitrary reduct. The paper uses the normal instance. At the reader’s suggestion the last paragraph now derives X ↠ A explicitly from confluence and normality of the bare A and links to the Lean proof.

[Mathematical review of the contraction](normal-identity.md) · [Review of the product test](normal-pair.md) · [Objection to an example in the bare case](bare-stop.md)

## Edition checks

This is an additional article. All 19 previous source and PDF pairs, including [two variables](../output/pdf/two-variables.pdf), remain unchanged. The article is self-contained and uses A4, 11pt Latin Modern, 3 cm margins, numbered results, mathematical proofs, a separate Lean section and local references. The source credit is TLCA 23 research notes. The [project build](../paper/README.md#build-the-papers) uses Tectonic 0.17.0. To reproduce the standalone check put only seven-nodes.tex in an empty directory and run

```sh
SOURCE_DATE_EPOCH=1797120000 RAYON_NUM_THREADS=1 tectonic --reruns 1 seven-nodes.tex
```

The standalone and repository builds were byte-identical. All four rendered pages were inspected. All fonts were embedded. The log had no warnings, missing characters or overfull lines. PDF annotations stayed inside each page. The 24 pinned source targets matched the public proof revision, and both external targets returned HTTP 200. The first build warned that the PDF bookmarks had changed. Replacing the numbered reference in the section title with a stable title resolved the warning.

| File | SHA-256 |
| --- | --- |
| seven-nodes.tex | `ed61d30006a429e4fbbd384f09d31720265dbe948edf92f449a62c44ad3e1311` |
| seven-nodes.pdf | `fc42ff7ae8b2898aaa90b5d00a7251f675d30805a320d3573f582e694f4bc431` |

See [the release issue](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/102) for public readback, CI and integrated commit.
