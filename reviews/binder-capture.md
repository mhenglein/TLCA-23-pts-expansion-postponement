# Review of the two substitution tests

14 December 2026 · [Results and limits](../notes/2026-12-14-binder-capture.md) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/e7c19bed4fcddc9709e474cc583ca16aec9018b9) · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124)

## Independent readback

Two agents read disjoint groups of Lean modules at revision `e7c19bed4fcddc9709e474cc583ca16aec9018b9`. Both reported no proof defect. They checked the source separately from the executable checks below.

* The first checked [CaptureRaw](../supplements/binder-capture/CaptureRaw.lean) through [CaptureLimit](../supplements/binder-capture/CaptureLimit.lean) and [CaptureStrict](../supplements/binder-capture/CaptureStrict.lean). The certificate types the particular marked term. The tag substitution argument sends the marker to a variable. The passive replacement in the template argument can be a neutral expression such as F z. Made is preserved by weak-head steps. Outside persists under arbitrary compatible reduction. The strict example has an R sort and no Made reduct.
* The second checked [CaptureOpen](../supplements/binder-capture/CaptureOpen.lean) and [CaptureFrame](../supplements/binder-capture/CaptureFrame.lean) through [CaptureFinal](../supplements/binder-capture/CaptureFinal.lean). A restricted comparison requires success for each pair satisfying its premise. It does not assert the existence of such pairs. RawCall concerns a template before substitution. Outside alone cannot exclude RawCall. The separate trimming proof uses only syntax and does not transport types. The arrow equivalence concerns existence of some sorted reduct. It need not preserve the exact assignment. The Hard control has an exact R sort, so the exclusions alone do not imply a failure of EP.

## Reproduction

Use a clean checkout of proof revision `e7c19bed4fcddc9709e474cc583ca16aec9018b9` on base `09ccad8c7a7db4de6096d426577401b7a6dde8fa` with the pinned Lean toolchain and Python 3.12. Choose a fresh receipt path.

```sh
bash supplements/binder-capture/replay-binder-capture.sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --output ../receipt-capture --formal
```

The supplement replay passed in a fresh clone on arm64 macOS with Lean 4.33.1 and one worker. Lake completed 471 jobs. [CaptureAudit](../supplements/binder-capture/CaptureAudit.lean) checked all 209 declarations in the table and 706 shared declarations in 27 upstream supplement modules. It permits only propext, Quot.sound and Classical.choice. It printed the axiom sets of 111 named theorems. Fresh kernel replay of CaptureFinal with its imports passed. The clone stayed clean.

| Module | Declarations |
| --- | ---: |
| CaptureRaw | 27 |
| CaptureMark | 32 |
| CaptureAvoid | 12 |
| CaptureOpaque | 5 |
| CaptureSeed | 10 |
| CaptureWitness | 11 |
| CaptureCompare | 13 |
| CaptureLimit | 9 |
| CaptureOpen | 5 |
| CaptureStrict | 4 |
| CaptureFrame | 4 |
| CaptureTrim | 27 |
| CaptureBarrier | 13 |
| CaptureShell | 8 |
| CapturePair | 9 |
| CaptureFinal | 20 |

The separate central reproduction passed 38 infrastructure tests with Python 3.12.5. It audited 4,440 declarations and replayed 714 local modules in a fresh source tree. It does not cover this supplement. E001 returned UNKNOWN and the overall research verdict remained INCONCLUSIVE. Both replays use installed runtimes.

SHA-256 under `supplements/binder-capture/`

```text
280ba09db942d57d6b888b3a286d1adf25b6be32b1ea9a77b42c4e1a717b0dae  CaptureAudit.lean
988fd4af2d902ea309854f34519894ccfa2029c546029c77aaef39f3e1733c8e  CaptureAvoid.lean
b8d658855be83e88a3cff777edcd05d5fde7f9d592d28f35deae1d374bad970a  CaptureBarrier.lean
8b0cb9e71af5341428d01db8137e971b27ef380d6289b25d62e449df7140f671  CaptureCompare.lean
cfc623cb093fe6275a292e578ce830943c5c6536c298babf59eba44273be2aff  CaptureFinal.lean
bcd6f587dc2f2071a552724c69ecdf7c52bfc5f113512d88f7d13a4861060ae6  CaptureFrame.lean
b3966220d91e7f63d24ca564fbb925388406b58df325633a7fd15fc18b828296  CaptureLimit.lean
a2dbc56afc94a2e02dca7a052be3371348138408993c834159820518f983af49  CaptureMark.lean
14065a8b15f1f9cdbb6f3b1097f9b62ca2ca5aeca69f669ead95bd8fec221adb  CaptureOpaque.lean
a5ad9b3befc330c0d3e0cf4980f972ca8b5a70933eeeb1df8a7a7c0e53c0314b  CaptureOpen.lean
bef6a7b9601f5d82a6abbbe5f1564ce5d234cb73930783676e74778c7cadd5f7  CapturePair.lean
95f6c5b8cc54af300489568b94d85eaa303d93c0a9ae4eaefbfa7d2aff8d221e  CaptureRaw.lean
e1319bab69434762b33df96d0ab7d2c1927631fc498aa52c77f55724bafd62e4  CaptureSeed.lean
de9a80fa5c4b3ef653009ad10005e0b320acda4f39dea75ac4adcd7c60601065  CaptureShell.lean
0cc029baa72146a8bec9ccaeed0d78aeed27cba193654b022788b82019da34f0  CaptureStrict.lean
35bbc75ddd9b728d1890d1e311d6891c4ba63bd76bf0af983a6a1162c904fdf7  CaptureTrim.lean
4f99597abf69de0efbd7f30740178a5c8321c0dba3043d2854aa12f2f5330a5f  CaptureWitness.lean
3087f0e5140cf084dc305dc4f3a20a6cf5f89f09476f64da9da230adf66e8fa6  replay-binder-capture.sh
```
