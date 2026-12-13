# Review of substitution with partially reduced types

13 December 2026 · [Issue 42](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/42) · [Lean revision baf7ca9](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/baf7ca92676ba577a6dad7faf47e5b478b92652d) over 4310631 · [C030](../research/claims/C030.md)

## Integrator readback

A tree contains only product and sort nodes. The relation permits replacing an entire application by a tree reached by ordinary reduction. Product reduction is componentwise, so this formulation also gives whole replacements at products. At a whole replacement the argument uses D subject reduction and inversion on the tree. It reconstructs the original formation rule in an arbitrary R-valid target. It never appeals to unrestricted R subject reduction.

The context proof covers changes to a suffix whose declarations already have R sortings in their new prefixes. The first product induction at a lambda keeps the old codomain and obtains a sorting of the new domain. The second uses the body's new type. In contrast, simultaneous substitution fixes the substituted annotation and uses preservation on the substituted product. The proof is valid even when a product rule is not uniquely determined.

The direct call theorem requires every compatible actual argument assignment below the annotation to have the specified match. Its tree corollary obtains this from the annotation alone. The single substitution theorem needs only one pair of witnesses. The residual criterion is a universal equivalence using Ω. Its separate reduct condition is equivalent to allowing both reducts to use the same declaration. There is no claim to have produced a witness to failure.

## Independent readings

The read-only Lean reviewer found no soundness gap in the definitions, projection, binder cases, exact subject, call theorem or remaining criterion. They flagged the description of the lambda step. The [outline](../research/approaches/A042.md) now distinguishes the context proof from the later substitution induction. The review referred to the typed limit example as an instance in Ω. The formal instance uses Delay.P, the one-sort system ★:★. The universal criterion uses Ω. These are distinct claims.

A second reader reconstructed the proof and also looked at Lean. They asked for explicit binder names and a precise statement of the no-tree condition. Both are included in C030.

A fresh mathematical reader used the original rules and C030 alone, without Lean. They recovered the two uses of product formation, projection, restoration, substitution and both examples. Their suggestions on componentwise reduction, whole replacement and direct call inversion are covered in sections 1 to 3. They found no gap. The hidden example excludes the proposed change relation for that input. It does not show that every weaker sufficient hypothesis must fail.

## Reproduction

Ran `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal` with separate scratch and output directories on clean baf7ca92676ba577a6dad7faf47e5b478b92652d. Python 3.12.5, Lean 4.33.1, macOS 15.7.9 arm64. All 35 infrastructure tests, all 547 exact axiom audits and kernel replay passed. The formal gate is separate from the infrastructure status. No experiments were registered. The run used the installed toolchain.

Of 36 additional declarations, six use no axioms, Tree.closed uses propext, 27 use propext and Quot.sound, and ChangeDomain.restrict and ChangeDomain.criterion additionally use Classical.choice. The latter two are the restriction by contradiction and the universal equivalence. No classical choice enters the positive substitution proof.
