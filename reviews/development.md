# Review of simultaneous development and the delay family

13 December 2026. An independent Codex reviewer inspected [Development.lean](../formal/FrontierResearch/Development.lean) and [Delay.lean](../formal/FrontierResearch/Delay.lean) at 9f664df. They checked the application side condition against R, the change of context in develop, the substitution direction at newly created redexes, and exact instantiation after lambda inversion. They found no missing case.

For the lower bound the reviewer checked that the endpoint of any k-round path reduces to the k-fold development, that every further subject reduct forces the same irreducible product, and that n rounds actually suffice. The positive and negative controls concern the extra condition. The family excludes a uniform delay bound and does not refute EP. No unresolved objection. The separate narrowed-context observation in Q006 was not part of this review.

The integrator checked the hypotheses against the prose, inspected the changes, and ran a clean checkout of 9f664df with Python 3.12.5 and Lean 4.33.1. All 35 tests passed, with 36 exact declaration audits and fresh kernel replay. There was no bounded search. From a clean checkout choose an unused output path and run

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output /tmp/TLCA-23-development-check
```
