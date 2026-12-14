# Review of the fixed-system sorting criterion

14 December 2026 · [Proof and limits](../notes/2026-12-14-cofinal-sort.md) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/30631c9c82eadafad38e3d03930a6c2bee632be2) · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124)

## Independent readback

Two agents read the proof. Neither found a defect within the stated scope.

* The first checked [the fixed-system test](../supplements/persistent-sorting/CofinalSortTest.lean) and [the selected reduction and split](../supplements/persistent-sorting/CofinalSortOrder.lean). The successful sort may change. The normalizing branch can take an arbitrary detour before the single contraction. A single development in the other branch may contract many redexes.
* The second checked [the gap and ranking](../supplements/persistent-sorting/CofinalSort.lean), [the six-sort control](../supplements/persistent-sorting/CofinalSortExample.lean) and the repair implication. Cofinality by itself does not supply an inhabitant in the original context or show that the lost term has no normal form. The proof of Gone uses a context extension and a separate non-normalization hypothesis. The rank bound is an extra hypothesis. The example witnesses no EP failure.

The new split does not give a universal reduction to the two C085 alternatives Gone and AtLambda. In the new normalizing branch the selected step need not be a lambda-input witness. The two C085 alternatives suffice under the ranking assumption.

## Reproduction

From a clean checkout of `30631c9c82eadafad38e3d03930a6c2bee632be2` with the pinned Lean toolchain and Python 3.12, choose a fresh output directory.

```sh
bash supplements/persistent-sorting/replay-cofinal-sort.sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --output ../receipt-cofs --formal
```

The first command passed in a clean clone with Lean 4.33.1 on arm64 macOS. Lake completed 145 jobs. [The audit](../supplements/persistent-sorting/CofinalSortAudit.lean) checked all 267 declarations across CofinalSort (93), CofinalSortExample (69), CofinalSortTest (27) and CofinalSortOrder (78). Only propext, Classical.choice and Quot.sound were allowed. Fresh kernel replay passed on CofinalSortExample and CofinalSortOrder with their imports.

The second command passed in a separate fresh tree with Python 3.12.5. It ran 38 infrastructure tests, audited 3,155 central declarations and replayed 506 local modules. This gate does not check the supplement. E001 returned UNKNOWN. The research verdict remained INCONCLUSIVE.

SHA-256 under `supplements/persistent-sorting/`

```text
53a114f2e3ebd46345c3eba368d61fb7c6b0cf6bd657e0f770e203347a5494af  CofinalSort.lean
33c02f5b3da4ad447cb02bb41e68a8667c70a89849ceefff9a383e047aeb0e5e  CofinalSortAudit.lean
234e7d99cb9cf0ebe717bea475b3ecb2693dd94c137cf00af1c9c4d0e9da2bb6  CofinalSortExample.lean
58a8c0a119dd92a0174d1c6ee526851281405d441ab12aba348602f88685b443  CofinalSortOrder.lean
89a227cecd5fcbe212003cab5141f889d32b2163ac2ed7f90096fe8240e80f3d  CofinalSortTest.lean
771078b69bb6d47c81b33ab684155e5df33c93e2399fcc6f68e9798a6b09a7ef  replay-cofinal-sort.sh
```
