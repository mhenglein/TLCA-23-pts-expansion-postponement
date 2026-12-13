# Review of restoration after erasing sort names

13 December 2026 · [C015](../research/claims/C015.md) · [Proof and audit](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/a0a3dfa4543b35ecd78bb7aa3c4121656cf892d8)

## Integrator readback

The target really is Delay.P, with one sort, one axiom and one rule. The forward transfer is universe polymorphic in the source. The final universal equivalences quantify over sorts in any Type u. The reverse implications use a one-element set there, then erase all output sorts to get back to Unit. The statements use historical Final through EP and the ordinary judgments before and after erasing sort names. They do not require a solution in the one-sort system as a premise of reflection. They require it to transfer EP.

Link includes exact lookup of renamed erased declarations and validity in R. The domain induction at a product is needed to avoid matching a codomain too soon. It survives the final reduction and weakening cases. Exact preservation of the erased output is checked at the end of each rule, even for a proper reduction of the assigned type. The joined domain at application need not have the same image. It never appears as a component in the result assignment. The codomain comes from the function proof and the argument in its substitution is the actual source subject.

Reforms asks for a product at any sort, in D. For a bare restored sort the earlier codomain reduces to it by confluence. Ordinary subject reduction supplies the required sorting. Functionality is used only on the other branch of functionalReforms. Availability of products for every pair is a separate sufficient condition. Neither condition is asserted necessary. The entire context is recovered by restoreContext using a completed lifting theorem in each prefix. No strengthening of a dependent type or conversion in R is assumed.

The earlier rank result leaves the one-sort system open. Replacing sort names does not reduce the β structure of annotations or impose a rank on their products. The [source check](../sources/README.md#translating-sort-names) distinguishes normalization transfers from the exact R assignment in this statement.

## Independent check

A second reader compared the definitions, judgment and transfer against the original. They checked domain joining, rebuilding the lambda, validity of each context prefix, and the difference between a class equivalence and a solution. Moving the namespaces to match the audited files at a0a3dfa preserved the proof bodies. They raised one scope objection. The first two class equivalences used Type at universe zero even though each forward transfer already worked across universes. At [14b773b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/14b773be3191dc8a1049ea2e0a15d994116334d0) we parameterized the single-sort translation by its target sort and proved Collapse.contains. The converse now instantiates the singleton in the requested universe and returns to the fixed system by that theorem.

The reviewer rechecked the revised converse at 14b773be3191dc8a1049ea2e0a15d994116334d0. PUnit in Sort (u+1) supplies a singleton in Type u. The translation to a chosen sort and the erasure on return keep the exact EP statement. The reader found no remaining scope or proof objection. [The separate control](many-sorts.md) shows why arbitrary multivalued specifications require further work.

## Verification

The combined [clean source revision fbe378b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/fbe378bbc9d328662c66a0cd8811dfb86be2a792) passed the fresh checkout, 35 infrastructure tests, 157 exact declaration audits and kernel replay with Lean 4.33.1. See [the command and scope](many-sorts.md#clean-verification). The later records change no proof, audit or toolchain files.
