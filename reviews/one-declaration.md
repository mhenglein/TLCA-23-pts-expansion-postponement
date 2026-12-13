# Review of One declaration suffices to test expansion postponement

13 December 2026 · [Issue 88](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/88) · [PDF](../output/pdf/one-declaration.pdf) · [LaTeX](../paper/one-declaration.tex) · [Claim](../research/claims/C062.md) · [Proof review](singleton.md)

## Mathematical reconstruction

The mathematical reader read the claim and then the article without opening Lean, prior reviews or build logs. They checked the direction of the rule against [Adams](https://tlca.di.unito.it/opltlca/opltlcasu30.html), and the substantive question against Poll's formulation. They reconstructed the proof from the sort demanded by the unused binder, the two possible sorts on the products, and recovery through the original dependent context. They found no reversal or counterexample.

* Page 1 repeats that each step in the two bodies is a single contraction, following the reader's recommendation. The allowed output in part 3 remains a reduct by any number of steps.
* Page 2 states that X:a is a hypothesis only of part 1. The two arguments for part 3 both use X = F. They do not rely on recovering an arbitrary assigned type.
* Page 3 spells out a dependent two-entry example, with the original declarations of Θ. A reduct of K(U) must have sort b to start the return argument. After inversion the demand is q on a reduct of U in Γ. Conservativity applies to the old domains and the recovered old body. It is not a claim about all subjects in the larger system.
* Page 4 gives a positive example for which the first product must change. The common reduct passes. The valid declaration x:a on its own fails even the ordinary premise. Neither example settles the question.

A separate reader compared the problem and [the proof](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/fe81ab464da37df82a19555c8b6d7208f587296a) including its controls. The lead checked the final article against these declarations. The article cites the prior [fixed fork theorem](../formal/FrontierResearch/PairWitness/Calls.lean#L57-L65) for the reduction from arbitrary specifications. The larger fixed specification changes the test in [C054](../research/claims/C054.md). No claim of novelty or solution is made.

## Publication checks

Ran `python3.12 paper/compile.py one-declaration` with Tectonic 0.17.0, one build thread and a 120-second limit. Rebuilt the final edition in an empty directory with only the TeX source using the command in its first lines. The PDF was byte-identical. The other 15 papers are unchanged.

Inspected all four rendered pages, text, equation and reference breaks. Checked A4, 11pt Latin Modern, 3 cm margins, embedded fonts, hyperlink bounds, citations, the 14 repository destinations against the pinned commit and all indicated line ranges. All 16 distinct targets returned HTTP 200.

| File | SHA-256 |
|---|---|
| one-declaration.tex | ee8b05596ab68bfb2d3f6549596c391122bc6ee796c082bacad3e80873d90d18 |
| one-declaration.pdf | d50ff05ead7291c51c3e97dedf682c60ce10307127492fef4f557cc1dd67e801 |
