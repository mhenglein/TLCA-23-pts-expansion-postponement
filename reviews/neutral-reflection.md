# Review of neutral reflection and permanent loss

14 December 2026 · [Results and limits](../notes/2026-12-14-neutral-reflection.md) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/5fdf64651b03199f7e174e53159b12d35cb652d7) · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124)

## Independent readback

Two independent agents read the proof revision, each covering a different group of modules. They found no defect within the scope below. Neither ran the replay.

* The first checked the [inverse map](../supplements/neutral-reflection/NeutralReflect.lean), [transfer](../supplements/neutral-reflection/NeutralCover.lean), [extension](../supplements/neutral-reflection/NeutralExtend.lean) and [open supplies](../supplements/neutral-reflection/NeutralSupply.lean). The decoder works under binders. Passivity pulls reductions back exactly. The variable bound is stable under insertion. The reduction from the source declaration to the principal return composes in the right order with the later sorted reduct. The proof needs a target context with weakly normalizing declarations. The construction does not supply such a target for every R-valid source.
* The second checked the [application](../supplements/neutral-reflection/NeutralApplication.lean), [suffix](../supplements/neutral-reflection/NeutralLoss.lean), [loop](../supplements/neutral-reflection/NeutralLoop.lean), [closed failure](../supplements/neutral-reflection/NeutralBoundary.lean) and [three tests](../supplements/neutral-reflection/NeutralFinal.lean). The same development number k transfers to the specialized domains. The suffix theorem uses the prescribed test, a normal telescope, a closed supply, two or more locals and Six. It does not itself assert a failure. The loop keeps its initial R sort and separates the syntactic reduction conditions. Each reverse implication for the three tests uses only the empty context. In the two closed failure equivalences the stated hypothesis Six is essential to the forward proofs.

The finite computation uses 13 and 3 developments of the C018 operands. These are sufficient counts, with no minimality claim. The structural no-normal-form argument does not depend on a search cutoff. The original attempt using a C088 representative faces a direction problem even after confluence. The principal return construction avoids it for the stated inputs. The general case remains open.

## Reproduction

Use a clean checkout of `5fdf64651b03199f7e174e53159b12d35cb652d7` on base `7648ebaaeb178eff54c31d3482d3ce03c269c659`. Use the pinned Lean toolchain and Python 3.12. The output path must be fresh.

```sh
bash supplements/neutral-reflection/replay-neutral-reflection.sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --output ../receipt-neutral --formal
```

The supplement replay passed in a new clone on arm64 macOS with Lean 4.33.1 and one worker. Lake completed 360 jobs. [The audit](../supplements/neutral-reflection/NeutralAudit.lean) checks every declaration, including generated declarations, allowing only propext, Quot.sound and Classical.choice. It also prints the axiom sets of all 95 named theorems. The audit passed for the following 231 new declarations and 265 shared ones. Fresh kernel replay of NeutralFinal with its imports passed. The clone stayed clean.

| Module | Declarations |
| --- | ---: |
| NeutralReflect | 37 |
| NeutralCover | 20 |
| NeutralExtend | 32 |
| NeutralSupply | 9 |
| NeutralApplication | 17 |
| NeutralLoss | 21 |
| NeutralLoop | 47 |
| NeutralBoundary | 15 |
| NeutralFinal | 33 |
| FixedRegularity | 144 |
| FixedRegularityFixed | 40 |
| ShortContext | 81 |

The separate central check passed in a fresh source tree. It ran 38 infrastructure tests in Python 3.12.5, audited 4,181 declarations and replayed 664 local modules. It does not include this supplement. E001 returned UNKNOWN. The overall research verdict remained INCONCLUSIVE. These checks use the installed runtimes and say nothing about whether Six holds.

SHA-256 under `supplements/neutral-reflection/`

```text
84fbb0f67cc67760cf3d70b006aa47fc59a5b6d909343244f80b2af22d15bcb3  NeutralApplication.lean
d4a70d5ae064c6c96a9fc7af05fc957017244c586b8ab7f72e2d498106254227  NeutralAudit.lean
60ff73cbc05ad3e2405d67a3b846cb54a26efbcd1e9724e66c7df2750b8eb82a  NeutralBoundary.lean
70437a5d0cac66c26449fa1e7abc78ade4a5e8adf3ce9381711641bb0527bac9  NeutralCover.lean
0ac9e29bec43263040ba21e4eecf4da7ee04b1251b6841a9d4298fd02f0bb44e  NeutralExtend.lean
13bed89a7f1dad17a907ee79d272cf661086d34ba3e83512b89d03bcb300bf13  NeutralFinal.lean
f24a23f5f45691f6b92528a2cbc05101b95e9ce638a4c340228b97e1ec049611  NeutralLoop.lean
b7cd89fb40cbd2c11510aec8ba2e85e8c5486f81a7588c81a939fcd2d138a4e1  NeutralLoss.lean
37947e129235f01826cb00cde7e4ba2c9e2686401a4d61b562a705c038614621  NeutralReflect.lean
4f0955587f9a1b66458fe95889ad1fae12b273b2596192caefe3b543a5ebb4b1  NeutralSupply.lean
89f5721a464162fd606d11a44ba80064cbfa923d5064ecc678ba111d2e2e7a31  replay-neutral-reflection.sh
```
