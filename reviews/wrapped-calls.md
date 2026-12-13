# Review of identity arguments and wrapped calls

13 December 2026 · TLCA-23 wrapped-calls · [7d52530](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/7d52530fa1e10fed0c97c2b7a7bbacf02444b3e9) · [Issue 61](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/61) · [C046](../research/claims/C046.md)

## Integrator checks

I checked the statement against Q038 and the [definitions](../formal/FrontierResearch/WrappedCalls/Descent.lean#L36-L52). In matching mode, X can undergo any renaming with a left inverse before its head computation reaches Y. Equal annotations up to weakening suffice. Ordinary conversion alone does not give this path. In particular, the accessibility result at line 103 is restricted at the source. Neither the auxiliary projection nor a blocked supply is a Q038 move by definition. The fixed context in [Chain.necessary](../formal/FrontierResearch/WrappedCalls/Chain.lean#L44-L65) is chosen after the late index. It need not type the whole original sequence.

The [loop](../formal/FrontierResearch/WrappedCalls/Loop.lean) demonstrates the failure of the test without use of the receiving parameter. There is a closed typed seed. One can choose successively supplied identities forever, but the receiver discards them. The [finite family](../formal/FrontierResearch/WrappedCalls/Checks.lean) gives arbitrary finite lengths. It provides no infinite path from one seed. The four-constructor bound uses readiness of the open term, a stable reduct and the stated root restriction. Only the narrower positions are covered by this Lean bound.

## Reproduction

I matched all 12 input hashes in the [original receipt](../results/wrapped-calls/replay.json) to the combined tree. The 78 additional entries preserve the groups in the [original audit](../experiments/wrapped-calls/check.py). Sixteen use no axioms, one uses propext, one uses Quot.sound, 51 use both, and nine use both with Classical.choice.

[Combined formal check](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/8cf631970ba56c0e2e335db39a6cb772526fa3a3) on 13 December 2026, Lean 4.33.1 and Python 3.12.5. All 38 tests, the exact axiom comparison for 1,173 declarations and fresh kernel replay of 180 local modules passed. All 486 tracked files matched the source hashes, including 185 formal inputs. Exit code 0. The empty experiment manifest at that revision gave INFRASTRUCTURE_ONLY. The [separate diagnostic](../experiments/records/E001.md) has since been registered. Its UNKNOWN status has no bearing on the kernel check.

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output "$(mktemp -d -t TLCA-23-check.XXXXXXXX)/results"
```

## Fresh independent reading

A separate reader reconstructed the reasoning from the question and the handoff at 9f1901d before checking the Lean definitions. They found no defect in the stated formal core. They emphasized the restricted source of Next, the left inverse in matching mode, the fact that the active supply can be erased, and the difference between a side sequence and a selection chain. I made the matching condition explicit in C046. The broader 2n estimate remains an ordinary argument only. They also checked that the first-round formal files agree with the revision named in the worker receipt.
