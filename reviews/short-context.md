# Review of the short context criteria

14 December 2026 · [Statement and argument](../notes/2026-12-14-short-context.md) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/cdab0e66561b7e3024eb7f00aec32fe55ece9885) · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124)

## Independent readback

Two independent read-only reviews checked [ShortContext](../supplements/persistent-sorting/ShortContext.lean) at d719fcd03ad02a6295ed90165cf1f40974237fac and [ShortContextPack](../supplements/persistent-sorting/ShortContextPack.lean) at cdab0e66561b7e3024eb7f00aec32fe55ece9885. The first file was unchanged at the second revision. Neither review found a substantive proof gap. The following points limit what follows from the proofs.

* The replay of q y g concerns this projection and a specific lookup. The call initially has two applications. The second becomes a redex only after the first contracts. The proof includes partial reductions, changes to annotations, and arbitrary further reduction of assignments. The last substitution for d uses e:e. It reuses the original product rule.
* An isolated failure has a missing typing of the five-node subject, with a sorted declaration and precursor. The exposed product gives the R typing of the call. Its type need not be the seven-node target. Adding two more variables produces the other judgment. Thus the [three-variable bound](../supplements/persistent-sorting/ShortContext.lean#L342-L349) concerns the exact fixed judgment. It is consistent with a shorter test.
* The [ordinary implication](../supplements/persistent-sorting/ShortContext.lean#L455-L476) needs the axiom and product output conditions stated there. The two instances supply these separately. A reduction from failure needs [C068](../research/claims/C068.md), and the Ω statement uses its universal equivalence. No step identifies one-sort EP with universal EP.
* [The closed pair](../supplements/persistent-sorting/ShortContext.lean#L353-L444) does not require the specified one-step meeting point to be normal. The proof handles all common reducts by factoring the head step through an arbitrary product exposure. Loss of every R typing is conditional. No infinite reduction is exhibited by these equivalences.
* [The selector proof](../supplements/persistent-sorting/ShortContextPack.lean#L73-L199) uses indices 2, 1, 0 for L, M, N. An assignment of the entire input requires a product for p N. Head factorization bounds that exact product, even if the type of p N can reduce by many other paths. Normality then turns the bound into equality. The assignment of (p L) e need only reduce from the weakened J.
* The positive controls check the three-variable and one-variable tests with unique assignments. The one-variable lower bound for ★ concerns normal subjects with unique assignments whose assigned types have no R typing. The 29 and 23 counts are not minimality claims. A failure of EP would supply a witness via the restricted equivalence. No unconditional witness is claimed.

## Reproduction

At `cdab0e66561b7e3024eb7f00aec32fe55ece9885` run the following from the repository root, with a new receipt directory.

```sh
bash supplements/persistent-sorting/replay-short.sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --output ../receipt-short --formal
```

The first command passed in a clean clone with Lean 4.33.1 on arm64 macOS. Lake reported 154 dependency jobs. The [supplement audit](../supplements/persistent-sorting/ShortContextAudit.lean) checked all 81 declarations in ShortContext and 51 in ShortContextPack. It also checked 144 in FixedRegularity and 40 in FixedRegularityFixed. Only propext, Quot.sound and Classical.choice were permitted. Fresh kernel replay of ShortContextPack and its imports passed. The clone remained clean.

The second command passed in the project's separate fresh source tree. Python 3.12.5 ran 38 infrastructure tests. The central formal check audited 3,155 declarations and replayed 506 local modules. The separate supplement replay is necessary because the central check omits these modules. E001 returned UNKNOWN and the research verdict remained INCONCLUSIVE. The infrastructure and formal gates passed.

SHA-256 under `supplements/persistent-sorting/`

```text
8577e03ee05f2515204af1e482fc1a86391434918a71561183152bb75368905f  ShortContext.lean
4003eb3671c4696a0e3a59d825483511000f19f6fda98def276f6f48ba5f1051  ShortContextAudit.lean
8cc848c016ced424f7f85df7b3dc88640c4242f2b14dcbae7256e62745120893  ShortContextPack.lean
4285e49702731bafff4b53fbc9203ae912f1edff61b781116a39c41bb17f81a1  replay-short.sh
```

The proofs establish equivalent tests. They leave historical EP open.
