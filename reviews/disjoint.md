# Review of the two readings

13 December 2026 · [issue 33](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/33) · [checked code](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/5a6325eaf633b4ef1078280e713b909a68978dbf) over b80f0de · [C022](../research/claims/C022.md)

## Integrator checks

The identity is typed at the actual type K at the call site. It is not an assumed conversion between a variable and a product. Inverting the n earlier calls uses a type convertible to an instance, with no typing at the instance required. The application after these n arguments gives the domain at which the identity is assigned. Its product codomain is the weakened K up to conversion by generation for the bound variable. This explains the extra move and why dropping it would invalidate the test.

The nonlinear step is meet. A simultaneous substitution might let a free variable expose a lambda that then consumes an argument. The simulation already allows such a hole-headed application. It does not let it claim a newly introduced bound variable. Joining with the first reading preserves each head and both paths. The two exit sets are disjoint. The induction establishes Whole, which has no exit constructor. A new reduct can be used for each finite repetition. No infinite term, reduction strategy, or infinite proof is assumed.

In SlotTest the new shorter example uses three arguments before the identity and only two before the last variable. The exclusion theorem needs four before that variable. The general theorem does not say a shorter example is guaranteed. The positive case is certified separately. The reader objection about the family arguments in [issue 32](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/32#issuecomment-7667343561) was withdrawn after rechecking product and abstraction. Both family typings are now individually certified by SlotTest.families.

## Independent review

A read-only reviewer checked the Lean declarations at 5a6325e against the PTS rules and C021. They confirmed the disjoint masks under binders, uniqueness of the head index, the refactored substitution proof, ordinary generation without a functional specification, the lookup and inverse shift, the extra argument count and both positive and negative controls. They stressed that Contains.leaf accepts an arbitrary raw substitution for a syntactic path claim. C022 makes this explicit. The reviewer also pointed out that incompatible needs a reduction to a particular term and proof that this term is normal. The result for weakly normalizing U uses exactly those two witnesses. No such witness is assumed for the unbounded path theorem. No global EP conclusion follows.

## Checks and scope

From 5a6325eaf633b4ef1078280e713b909a68978dbf ran `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal` in a clean source checkout with dedicated temporary and result directories. On macOS 15.7.9 arm64, Python 3.12.5 and Lean 4.33.1, all 35 infrastructure tests, 292 exact axiom checks and fresh kernel replay passed. No registered experiments. The two affected C021 modules now export a formerly local auxiliary proof and its consequence for free heads. C021 and all its controls were replayed unchanged at their interfaces. Among 22 added audit entries, substitutionFits and meet are axiom-free, readFree uses propext, and 19 use propext and Quot.sound. There is no external proof dependency for this result.
