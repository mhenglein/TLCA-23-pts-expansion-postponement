# Review of the five-node assignment

13 December 2026 · TLCA-23 pair-witness · [685fb36](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/685fb365ddeea04d30f8dab8139868055673264c) · [Issue 62](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/62) · [C047](../research/claims/C047.md)

## Integrator checks

In [the rule table](../notes/pair-witness.md#the-finite-test), r:r supplies the annotation. The only rule with domain sort r has second input q. Reading the predicate backwards thus forces a sorting at q of a reduct of U. There is no axiom with source q. This rules out an application at q, including the residual where the root redex has not yet contracted. A common reduct of U and V alone would not carry the required sort. I checked the test uses one step from I to J and neither direction of reduction between U and V.

In the converse, [Finite.lean](../formal/FrontierResearch/PairWitness/Finite.lean) filters the old table before adding the column. It codes the exact starting contractum and context. The added rules and sorts can be mapped back because of the column. The conclusion permits a new signature for a witness, and says nothing about finding one by bounded search. The five-node count includes annotations and counts variables and sorts, unlike the mass in C046. [Rank.bound](../formal/FrontierResearch/PairWitness/Rank.lean#L154-L166) limits a special way of iterating a demand. It requires a variable directly applied to the selected lambda and the same context at every visit.

## Reproduction

I checked the output for all 52 declarations in the [scoped audit](../experiments/pair-witness/Audit.lean). Six controls were already in the global inventory. Of 46 new declarations two use no axioms, 35 use propext and Quot.sound and nine also use Classical.choice. I reran the [probe](../experiments/pair-witness/probe.py) in a separate output directory. Its output matched [the recorded JSON](../results/pair-witness/probe.json) byte for byte.

[Combined formal check](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/8cf631970ba56c0e2e335db39a6cb772526fa3a3) on 13 December 2026, Lean 4.33.1 and Python 3.12.5. All 38 tests, the exact axiom comparison for 1,173 declarations and fresh kernel replay of 180 local modules passed. All 486 tracked files matched the source hashes, including 185 formal inputs. Exit code 0. The empty experiment manifest at that revision gave INFRASTRUCTURE_ONLY. The [separate diagnostic](../experiments/records/E001.md) has since been registered. Its UNKNOWN status has no bearing on the kernel check.

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output "$(mktemp -d -t TLCA-23-check.XXXXXXXX)/results"
```

## Fresh independent reading

A separate reader reconstructed the ordinary proof and inspected the Lean statements at 9f1901d. They found no material mismatch. They asked to distinguish a missing axiom with target q from a missing one with source q in the argument for terminal products. Both hypotheses are available. I spelled out which inversion uses each direction, and made the q and r names correspond explicitly to last and testSort. They confirmed the conditional nature of the witness, the two bounds with different shapes and the inconclusive status of the finite diagnostic.
