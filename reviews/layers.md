# Review of the extension theorem

13 December 2026. [C010](../research/claims/C010.md) · [Projection](../formal/FrontierResearch/Residual.lean) · [Typing](../formal/FrontierResearch/Layers.lean)

An independent reader of the outline identified the problem with variable annotations. Substitution closure at a variable implies permission at every term. Dropping closure would need a new proof of projection, since the other side of a diamond can substitute into that very annotation. The reader also asked that matching cover all assigned products of an actual retyped lambda. Matches quantifies over these products. The typed W example shows why the variable issue is unavoidable in this proposal.

A separate reviewer checked the proof commit against the historical target. They checked projection across contraction and changes to annotations, substitution and instantiation, the two uses of product induction, the retyped lambda in the application case, and the base and finite cases. They found no gap. They distinguished the absence of a finite solution via noFinite from the stronger barrier. In the one-sort example any family meeting the final matching condition, even an infinite one, must be extensionally universal. This leaves preservation for the universal family open.

The integrator checked the changed product, the use of the old path only after one new round, the order of projection, the closed delay family and the actual typing of W. There is no unresolved disagreement. This result neither assumes normalization nor proves unrestricted EP.

A clean source checkout at acabdf1a9c4afda7edef67a878267a666be9d08d passed 35 tests, 69 exact axiom audits and kernel replay with Lean 4.33.1 and Python 3.12.5. No bounded experiments were registered. Use an unused output path.

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output /tmp/TLCA-23-layers-check
```
