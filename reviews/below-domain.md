# Review of retyping below the requested assignment

14 December 2026 · [Note](../notes/2026-12-14-below-domain.md) · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Checked proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/c4bf9f90281cc523da28ee23a40389f5b5df4939)

Two independent readers checked the two groups of three modules against the imported hypotheses. Each performed a source review. I checked the proofs with Lean, reran the audit and replay in a clean GitHub clone and checked the repository separately. No material defect was reported.

* The path search stops at a written lambda. Failure at the chosen lambda does not automatically imply failure of an enclosing subject. A separate construction gives a missed target for that lambda itself.
* The same depth works for all usable V below C. Loss at j includes V itself. Other sorts for that type remain possible. A normal reduct must have some R assignment to give the excluded prefix.
* The comparison uses maps that supply R answers as well as ordinary typings, and requires Good on the relevant image. Its conclusion on sorts permits further subject reduction. In the main inference theorem N itself is fixed.
* During readback I simplified the codomain transport in Row.form to use the very input sort from ordinary formation. The same transport supplies its conversion premise and the recursive sorting. The final version passed compilation and replay.
* No proof here removes the initial R derivation or provides an R sorting of an arbitrary target. Good cannot simply be added to the [C114 failure](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/4edf5f36f82d9a31497bff1a660b37480c746bc4/research/claims/C114.md).

## Reproduction

Use `c4bf9f90281cc523da28ee23a40389f5b5df4939`, its pinned Lean toolchain, Python 3.12 and an unused output path.

```sh
bash supplements/below-domain/replay-below-domain.sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --output ../receipt-below --formal
```

The first command passed on arm64 macOS using Lean 4.33.1. Lake reported 548 jobs. The script rebuilt the supplement and its supplemental dependencies into a temporary directory. [BelowAudit](../supplements/below-domain/BelowAudit.lean) checked all 131 local declarations against the allowlist propext, Quot.sound and Classical.choice and printed dependencies for 36 theorems. Fresh kernel replay of BelowGood passed. The GitHub clone stayed clean.

| Module | Declarations |
| --- | ---: |
| BelowLocate | 40 |
| BelowPrefix | 16 |
| BelowNormal | 16 |
| BelowSupply | 13 |
| BelowCompare | 26 |
| BelowGood | 20 |

The separate central reproduction passed 38 tests on Python 3.12.5, audited 4,949 declarations and freshly replayed 818 local modules. The central checks exclude supplements. E001 returned UNKNOWN, leaving the central experiment INCONCLUSIVE. Both runs used installed runtimes.

SHA-256 under `supplements/below-domain/`

```text
97060d1949f0aaf50cc99cef490ebd718e8430dfe7c1778bf7d05af8c5fdbb72  BelowAudit.lean
55f4634dffeaca7c812cce9d12fa4a98270f032fb577cae3a53ffeee39b3d80c  BelowCompare.lean
baf198a9560bddfd7257ec48fdc800aa957224e92686e67c9ded60b4afac8137  BelowGood.lean
34f0806459a750f51703a1da9f28fbf65d74e670f5f8e03b9b6f79445bf02282  BelowLocate.lean
b588424cb2f427f63aa56f87957c2a6b497b8d2849c476f72d7e32c197527397  BelowNormal.lean
647ac2adfd178f8abd866150963a86c4899e112ba00b540739f1fa26dfef966f  BelowPrefix.lean
1fc7ae452ddf95e94bffb41b909179d42f216cd8919550f0fb128d686c13343a  BelowSupply.lean
9c707755325827e44cce421e5a1f3049a7828fa2b3cd70aad18b79a491209215  replay-below-domain.sh
```
