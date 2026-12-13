# Review of paths through product types

13 December 2026 · [Issue 32](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/32) · [checked code](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f60e8c02c3e4cff061aac9816b66509adda12427) over e477658 · [C021](../research/claims/C021.md)

## Scope

Read back the ordinary typing in Rules, the weakening case of Uniqueness.view, the order of Spines.feed, and the new declarations. Each word omits the final argument from the list of codomain moves. It then takes one domain. At a marked codomain the binder is remembered. Each subsequent codomain shifts earlier indices. An exit requires an actual occurrence at the head with at least one move left. A zero-length remaining word is already complete.

The substitution simulation allows an arbitrary term at an entire hole-headed application. This lets an instantiated lambda consume the next argument without requiring the same head step on the open side. The other case uses the split from C013. In a later codomain the image of the earlier inert argument cannot introduce a head referring to the new binder. Confluence transfers possible words between convertible types. An attempted refutation needs every assignment to fail, while the positive certificate here gives a single explicit sorted result.

## Independent attack

A separate reader tried a frame in which the final argument is ★ and the parameter u has type A → Πx:★.B x. With A ↠ ★ → B ★, supplying the identity can force one more visit by the existing pattern. Specializing the earlier loop directly would instead need the generic A to expose a product, which is impossible for a variable. The reader suggested carrying the argument with its function. The earlier loop works at ★ and does not establish such a construction. Also, taking B constantly ★ at every stage cannot meet the proposed recurrence with the displayed product frame. One would need a join of ★ with a product.

## Independent code review

A fresh reader reconstructed the statements from the four Lean modules at f60e8c0. They checked the exact intermediate type and common context of Chain, both variable lookups in the nonfunctional case, the treatment of substitutions and binder shifts, height plus one at a normal form, and the second copy in early. They confirmed that the certificate in partialCall gives both the assignment and sorting in [K]. They checked the two live arguments and the two-call cycle. They emphasized that the impossibility result needs the unmarked path condition and that no reduction of EP to this particular kind of cycle has been proved. The general path condition still allows marks. Reflection is in SpineDepth and uses the simulation in Saturation.

## Verification

The proof sources, imports and exact audit entries at f60e8c02c3e4cff061aac9816b66509adda12427 were replayed from a fresh source checkout using `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal` with private output and scratch directories. macOS 15.7.9 arm64, Python 3.12.5, Lean 4.33.1. All 35 infrastructure tests, 270 exact axiom checks and fresh kernel replay passed. No experiments were registered. The four new Lean modules use no external proof library. Five of the 23 additions are axiom-free. Saturation.simulate uses propext. The other 17 use propext and Quot.sound. The certificates use positive computations only. The impossibility theorems quantify over derivations.
