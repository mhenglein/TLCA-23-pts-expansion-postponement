# A rule condition for a fixed specification

13 December 2026 · [Issue 79](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/79) · [C050](../research/claims/C050.md) · [Proof and controls](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/c408e9e26acf51e9bd635ca4a108f30abc38b3c0/formal/FrontierResearch/PairedFit.lean) · [Review of the diagonal argument](paired-sort.md)

## Statement and dependencies

The [test](../formal/FrontierResearch/Pair.lean#L9-L15) quantifies over independent declarations in one fixed P. Its output is existential, with no prescribed choice among reducts. The two inputs to [the new condition](../formal/FrontierResearch/PairedFit.lean#L9-L15) run in opposite directions. Starting with a possible exact missed sorting, the first uses the earlier rule closure to reach an output pair. Starting at that output pair the second follows matching products down to equal input sorts. Neither test requires the two paths to use the same product formations.

The [proof](../formal/FrontierResearch/PairedFit.lean#L17-L31) does not use the body typing inside the proof of the fit criterion. It uses both R sortings. It explicitly handles an R-sorted reduct at q before requesting an alternative rule. Otherwise the empty reduction is among those excluded. This licenses the exact failure trace as well as the stronger failure trace. The selected product rule has the original **first** input. Its output is free. Only [Companion.sufficient](../formal/FrontierResearch/Companion.lean#L53-L66) uses the pair test, and necessity uses the original historical last step. Both remain in P.

At seven sorts the earlier condition demands a rule with inputs o,p which does not exist. The new path cannot leave distinct outputs and reach a diagonal. [Test.inhabited](../formal/FrontierResearch/PairedFit.lean#L85-L96) checks that the rule triggering the earlier demand forms an actual product. The separation is between rule tests. We have no conclusion here about all two-variable applications in this specification.

## Independent reading

A fresh reviewer read the two drafts and checked the problem, C019 and C026 before comparing the declarations. They confirmed the historical orientation and the quantifiers of the independent declarations, the order (p,q) at both applications of symmetry, the implication from the earlier condition and the seven-sort separation. They found no substantive mismatch. They noted that Lean states negation of inertness, whereas the draft said there is a path to an active sort. Both claims now identify the use of classical logic. In the reader's description the list of inputs of p-rules omitted o and q from (o,q,p). The key fact is that none of the p-rules uses i. The [complete table and case split](../formal/FrontierResearch/PairedFit.lean#L34-L83) and ordinary argument both include that rule.

## Combined check

The eight checks for this step include five with no axioms and three using propext, Classical.choice and Quot.sound. The proof snapshot includes the earlier [Q043 comparison](leaf.md), [new article](active-results.md) and [corrected diagonal controls](paired-sort.md#checks-and-corrected-failure). Reproduce at [c408e9e](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/c408e9e26acf51e9bd635ca4a108f30abc38b3c0) with Python 3.12.5 and Lean 4.33.1.

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output "$(mktemp -d -t TLCA-23-paired)/check"
```

A clean checkout with one worker passed the research checks, 38 tests and the Lean build. Lean checked the axiom lists of 1,216 declarations and replayed all 185 local modules in a fresh kernel. All 518 source digests matched. E001 reproduced the committed output, including `UNKNOWN`. This diagnostic leaves the aggregate research status `INCONCLUSIVE`. The formal check passed independently.

Input digests at that revision are SHA-256.

```text
a2f288598f2639eaf2cd91d6a641b5bc8a35dd19cc5cbf8c6a02d81ea410411e  formal/FrontierResearch/PairedSort.lean
99079d75de9bb466df6a98f6cf04fc69e7854f51073ce23d4d384c93d2f1c435  formal/FrontierResearch/PairedSortTest.lean
111e5452a70c55d56689b0b06dacc7885dd1fa42009a650cc6f23fa8fc2c63d4  formal/FrontierResearch/PairedFit.lean
5cc2843a0eb2a50ddd7a58844a6e011e7f22dee849e0cc69d63cb55ee448b6a7  formal/audit.json
95bfa0bc2e5568570095c9089797f1d7dce0425154ac0d29d295a32339a6da90  formal/AxiomAudit.lean
```
