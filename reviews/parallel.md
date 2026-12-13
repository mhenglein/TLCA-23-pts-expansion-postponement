# Review of the parallel criteria

13 December 2026. An independent Codex reviewer read [Parallel.lean](../formal/FrontierResearch/Parallel.lean) at aec581f against the earlier criteria. They checked projection, iteration by round count, ordinary subject reduction in the forward directions, and the dependency from the lambda test to the one-step test to direct calls. They found no circularity.

The reviewer checked the product case under context reduction, weakening, both forms of application and the substitution in contract. To disambiguate the direction in the review summary, the code has L →* A →* W →* K. The annotation L reaches the argument's inferred type W. The new binder K is below W. There is no need for W →* L. The reviewer agreed that the conclusion remains conditional.

The integrator checked the statement against the mathematical proof, the three visibility-only changes in the imported modules, and the axiom inventory. A clean checkout of aec581f passed 35 tests and the kernel replay of all 23 audited declarations using Lean 4.33.1 and Python 3.12.5. No search experiment was used. Run the command below from a clean checkout, choosing an unused output path.

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output /tmp/TLCA-23-parallel-check
```
