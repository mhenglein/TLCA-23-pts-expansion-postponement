# Review of exact application and substitution

14 December 2026 · [Results and limits](../notes/2026-12-14-head-delivery.md) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/5cb0e241670d11b75952985c12b02ce43948161c) · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124)

## Independent readback

Two agents read disjoint groups of proof files at revision `5cb0e241670d11b75952985c12b02ce43948161c`. Neither ran the replay. Both reported no defect in their scope.

* The first checked [HeadCast](../supplements/head-delivery/HeadCast.lean) through [HeadGenerate](../supplements/head-delivery/HeadGenerate.lean). The source and target telescopes are independent. The cast requires a target of sort e. It returns the source instance by a root contraction and telescope contractions. The continuation has a dependent return. The two paths deliver the exact function and argument. Arbitrary compatible reductions in the move and application lemmas align the indices. They do not replace the weak-head delivery witnesses. The final step uses the first product, with the weakening removed after instantiation.
* The second checked [HeadFlatten](../supplements/head-delivery/HeadFlatten.lean) through [HeadFinal](../supplements/head-delivery/HeadFinal.lean). The ordinary substitution may use nonnormal actuals. The template and its type must both be normal. The C104 conclusion fixes the declaration index and round, and only excludes application trees with normal leaves among its reducts. The ★ control separates that condition from the existence of a Closure presentation. Each C107 equivalence concerns a restricted predicate class. The exclusion theorem assumes Six and a lost L. It does not construct such an L or infer loss from failure of representation.

## Reproduction

Use a clean checkout of proof revision `5cb0e241670d11b75952985c12b02ce43948161c` on base `062b2664ed7dace2ae670a77e947de956f85211a` with the pinned Lean toolchain and Python 3.12. Choose a fresh receipt path.

```sh
bash supplements/head-delivery/replay-head-delivery.sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --output ../receipt-delivery --formal
```

The supplement replay passed in a fresh clone on arm64 macOS with Lean 4.33.1 and one worker. Lake completed 450 jobs. [HeadAudit](../supplements/head-delivery/HeadAudit.lean) checked the axioms of all 145 declarations in the table and 496 shared declarations in the 12 modules of the [prior replay](neutral-reflection.md). It permits only propext, Quot.sound and Classical.choice. The audit also printed the axiom sets of all 79 named theorems. Fresh kernel replay of HeadFinal with its imports passed. The clone stayed clean.

| Module | Declarations |
| --- | ---: |
| HeadCast | 2 |
| HeadValue | 19 |
| HeadBind | 11 |
| HeadApply | 9 |
| HeadProgram | 5 |
| HeadTree | 3 |
| HeadGenerate | 3 |
| HeadFlatten | 4 |
| HeadSubstitution | 13 |
| HeadClosure | 22 |
| HeadPredicate | 10 |
| HeadLoss | 25 |
| HeadControl | 12 |
| HeadFinal | 7 |

The separate central reproduction passed 38 infrastructure tests with Python 3.12.5. It audited 4,440 declarations and replayed 714 local modules in a fresh source tree. It does not cover this supplement. E001 returned UNKNOWN and the overall research verdict remained INCONCLUSIVE. Both replays use installed runtimes.

SHA-256 under `supplements/head-delivery/`

```text
7e7de6095037c2ecfaf1f13ed8593d0f5e1b20e33e5a5bdc4c7ba9f1839a7871  HeadApply.lean
ec38ee076aed1c5dc225bd1c764201b03bc4fef98c205f85b1a319ab09766d8c  HeadAudit.lean
a6d479026cfa5427d7ca0d57f44f7c1498f9e316471544baa7deea8f0ef43346  HeadBind.lean
e9ad46997f603275690a213c7aa872f785fe80c5a149d52f6f11ecb0e0bd557c  HeadCast.lean
962f2a5b3aeb1ea317d28967a29c1ad38ab14338410b6fbbf99681f02353a0a2  HeadClosure.lean
c936c915617e340ad8853f6e664d0a442647a40e20ee87442aa98d83679becc7  HeadControl.lean
64b686e51ee77ebd6aba8c3389d9ddb8d2ad114d803d453d3ac9b2f07caf09c8  HeadFinal.lean
b48dca22b96a0cc4c43b49055b73029ee83517d35454dab6dfa892e9cb016079  HeadFlatten.lean
e073b84eb17ba9dfa9fdab38d2873dcd76e9a93bcb4e5f3e78544940def92946  HeadGenerate.lean
f0668a8519aacf32cbb8c1e3b8fd4c7b78a3e64afab5ca4f47fb6520fd7189cf  HeadLoss.lean
6bece51343f4b29cde4387af9c464e82b94dcaaba4e2c72087876b06e5ce5966  HeadPredicate.lean
509b2cf6a6392a9093b35dc0927a297d46aa6e429a8251caa513dce73e8ffb39  HeadProgram.lean
dd3754a54a9298d90a3722a68ea7680088c1f4a82c3f744826f08e88c502983d  HeadSubstitution.lean
33aa771428e97aa97a1f1064c4b0a18cd6f7a9c50416910e29a7da8c669bbf06  HeadTree.lean
5846ca35ce74dd8bc467614ce8f9c24e1282b3ff7573bb1849b2bce32524eff9  HeadValue.lean
320efb23cda534a70b7e47c4d8e776c6ee72f53e6ed39bc2770aebafddb4fe09  replay-head-delivery.sh
```
