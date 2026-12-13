# Review of grade growth

13 December 2026. [C009](../research/claims/C009.md) · [Lean](../formal/FrontierResearch/Growth.lean)

An independent reviewer worked from the outline and the verified definition of grade, then checked the proof at 32e9967261d029fe5523fe8392c2aa64f376e49a. They found no gap in the lower bound across arbitrary result types, trailing reductions, weakening and both binders. They confirmed the zero case and the impossible path from ★ to Y for each positive case. Their scope correction is important. The test requires an R judgment at the developed type and imposes no condition on its new proof cost. The upper bound supplies that judgment.

The integrator checked the de Bruijn indices in both functions, the substitution in the type of G J, the original proof without reduction, and the distinct claims about the first and second developments. No unresolved dissent. The second development uses an assigned-domain reduction. Its grade is zero.

A clean source checkout at the proof commit passed 35 tests, 51 exact axiom audits and fresh kernel replay with Python 3.12.5 and Lean 4.33.1. No search experiments were registered. Use an unused output path.

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output /tmp/TLCA-23-growth-check
```
