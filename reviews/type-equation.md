# Review of the recursive type equation

13 December 2026 · [issue 34](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/34) · [checked code](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/12d416342b43abc0dc64a0d2910e48f5f8b80233) over 4de8cf1 · [C023](../research/claims/C023.md)

## Integrator checks

The equation quantifies over a closed sorted H by way of its derivation. The fixed point at ★ depends on F. Only the uniform version requires one term for every type and function. Unfolding that term does not use any conversion of its two inputs. In the first diagonal the result ★ is normal. In the second diagonal it is essential that the new J reduces to the actual product. A mere conversion could leave only a reduct of the desired codomain. In particular the proof of changeResult does not assume general R subject reduction.

The negative control uses inversion at an arbitrary type, not just the displayed ★. The postponement comparison has two ordinary hypotheses and uses normal targets. The critical substitution discharging three declarations is justified by the derived inhabitant. The ordinary uniqueness lemma applies only after passing to D in this functional example. These checks give no existence result for H and no decision of universal EP.

## Checks

Ran `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal` at 12d416342b43abc0dc64a0d2910e48f5f8b80233 in a clean source checkout with dedicated temporary and result directories. On macOS 15.7.9 arm64, Python 3.12.5 and Lean 4.33.1, all 35 infrastructure tests, 328 exact axiom checks and kernel replay passed. No registered experiments. Of 36 new entries, Feedback.polySorted and Feedback.atStar have no axioms. The other 34 use propext and Quot.sound. The proof has no external theorem dependency.

## Independent review

A read-only reviewer inspected the four modules and Rules.Final at 12d4163. They checked both branches of Near.call, substitution and closedness for visible and run, the separate choice of J, the uniform quantifiers and annotations, and ordinary inversion under functionality after Subject.sound. They found no proof or orientation error. They highlighted the two ordinary hypotheses on postpone, the restriction to the one-sort system, and the fact that noNormal leaves nonnormalizing candidates open. No additional build was run by this reviewer.

An independent attack suggested a shorter frame with just an identity. The integrator found the missing product exposure and gave an explicit zero-cost trace in [A034](../research/approaches/A034.md). The shorter argument is excluded from the result.
