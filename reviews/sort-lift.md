# Review of the cycle condition for cofinal sort recovery

14 December 2026 · [Proof note](../notes/2026-12-14-sort-lift.md) · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Checked tree](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/8d248070df9719f105b07d15e6df432668ce5afd)

## Independent checks

Two independent readers reviewed the source in three groups. They worked read-only. The reviewed proof modules were unchanged in the completed tree. The audit and script expanded as modules were added. I ran the builds, axiom checks and replays and reviewed the interpretations. Neither reader reported a material mathematical defect.

* [Finite selection and product decomposition](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/ff8ea7dcc8aebb9e880a08dae44cb2182d5e19b3). The first reader checked that Often.pick uses confluence only to move cofinality back to an earlier subject, that finite alternatives are sufficient, and that the codomain moves from a later binder to a chosen R-sorted earlier binder. Choosing a cofinal sort does not say which one it is.
* [Edges, substitution, descent and cycle](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/571017318dcd92580b2a28c5b3ce18972168f563). The second reader checked that the ordinary map for the new declaration uses conversion, that the application case uses the stored comparison before instantiation, and that Exit reaches a changed edge through actual losses. The return path runs from its target back to its source. The rank theorem uses finite input pairs per output. The cycle extraction additionally uses a finite palette. The graph follows abstract sort pairs and supplies no reduction cycle on terms.
* [Two-sort control](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/8d248070df9719f105b07d15e6df432668ce5afd). The first reader checked all axioms and rules, the Twin witness forcing the missing rule, the old active self-loop, and both sorts of the example. The example uses the empty context. It verifies non-normalization and recurrence of both sorts. It does not satisfy the missing-sort premise of C085. The new theorem only removes the Conflict alternative.

I checked the open alternatives against [the central criterion](../formal/FrontierResearch/LambdaInputCriterion.lean), and the source, target and changed input order against the two alternative formations. Ordinary typings on convertible terms are joined before comparing sorts. The proof uses no reduction-only subject reduction.

## Reproduction

Use revision `8d248070df9719f105b07d15e6df432668ce5afd` on [the public base](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d1704d39da52a4e20bf44ffcd5f4c02a5a76221a) with the pinned Lean toolchain, Python 3.12 and a fresh output path.

```sh
bash supplements/sort-lift/replay-sort-lift.sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --output ../receipt-lift --formal
```

A clean GitHub clone on arm64 macOS passed the first command with Lean 4.33.1 and 261 Lake jobs. It also compiled CloudPilot23, Recovery, CofinalSort, PersistentSorting, LoopCofinal, LoopSorts and LoopBody from this checkout. [LiftAudit](../supplements/sort-lift/LiftAudit.lean) checked all 151 declarations of the nine new proof modules, permitting only propext, Quot.sound and Classical.choice, and printed dependencies of 51 named results. Fresh kernel replay of LiftControl passed. The clone stayed clean.

| Module | Declarations |
| --- | ---: |
| LiftCofinal | 11 |
| LiftProduct | 6 |
| LiftEdge | 45 |
| LiftFormation | 3 |
| LiftCompare | 22 |
| LiftCycle | 22 |
| LiftTransfer | 9 |
| LiftTable | 24 |
| LiftControl | 9 |

The separate central reproduction passed 38 tests on Python 3.12.5, audited 4,641 declarations and freshly replayed 757 modules. It excludes this supplement. E001 returned UNKNOWN and the central research result stayed INCONCLUSIVE. These checks use installed runtimes.

SHA-256 under `supplements/sort-lift/`

```text
2c4a23c8fccf0dbf1c4fb3de160649ee35cc0760dc7dee79d9e96b8f6aca6e3c  LiftAudit.lean
d1236ce7f232ab3e35e4235c709048003dbdcd20347888e065e0dec5601c6392  LiftCofinal.lean
7e5f374e916cb5d3b42176768203fd9fa5bcda10750732e94f9bf4e89dd1054e  LiftCompare.lean
c443fb18ebeecd38b1684caa0d4a5e2da2610b985d05686dddcac746e6226bf6  LiftControl.lean
42180f019cda433035161d2086f78e09a75cb297b0da8388c386ad525e43027f  LiftCycle.lean
1eb16047483db42ca53d064dd2dc019fa8f45752e56150ac44e746932fdfeebd  LiftEdge.lean
48fbc8c90cd7bf75c5698c51a13ecee9c8e8c4e5dea868f12bc5332c860a6de0  LiftFormation.lean
9b4a27cd0f5b437cf1358b07ce35379fa4b5891bf93e7dfd20f101914faa3644  LiftProduct.lean
2b042bd6e8fd1f017dac5333ab6e0f90578a6e68500ad5cd7760c7c17a1a99d3  LiftTable.lean
9d855ea6a95c679833e4be0d83a08359180c528481f05639f0ed7891a0e18d4b  LiftTransfer.lean
7f8dda5122937a72d7191609335729a526c3358d1ce12a2934379d89f4a4eacf  replay-sort-lift.sh
```
