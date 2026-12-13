# Review of the open call

13 December 2026. [C011](../research/claims/C011.md) · [Lean](../formal/FrontierResearch/Probe.lean)

An independent reader checked the outline, the historical target and the proof at a4c2a57141c27b63968946d457c21647ca4ce0eb. They confirmed the capture-free cancellation in tag, both cases of split, the contradiction at different irreducible annotations and all clauses of force. They checked that the control's q has the unique type V in R. They emphasized that projection is required in addition to congruence, substitution closure and inclusion in β reduction. They suggested the equivalent formulation of the application to EP using a cofinal relation and Products.

The integrator checked both directions, including the case of empty sort sets in the raw result, the exact product sort quantifier and the fact that the auxiliary annotations need no typings. No unresolved disagreement. Cofinality says that one can reach a further reduct, with no claim of path equality. The historical question still requires a product formation argument.

A fresh source checkout at the proof commit passed 35 tests, 78 exact axiom audits and kernel replay with Python 3.12.5 and Lean 4.33.1. No bounded search was used. Reproduce in an unused output path.

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output /tmp/TLCA-23-probe-check
```
