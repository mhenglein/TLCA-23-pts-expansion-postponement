# Review of the single identity test

14 December 2026 · [Proof and limits](../notes/2026-12-14-sole-redex.md) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/a7f96882f20349cebe65fda2dac42905ac9ea651) · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124)

## Independent readback

Two agents independently read different parts of the five local proof files. They found no defect within the scope below. They did not run the replay. The separate runs are recorded below.

* The first checked [the general copy test](../supplements/sole-redex/SoleRedex.lean), [the two-argument test](../supplements/sole-redex/SoleRedexFixed.lean) and [the identity replacement](../supplements/sole-redex/SoleRedexIdentity.lean). The proof of closed specialization precedes its use to factor the precursor. There is no assumption that the instance normalizes. In the written identity redex, weakening moves the declaration of h through h, k and d. At the specialized call under g:W the identity annotation need only convert to W. This distinction is essential.
* The second checked [the selector construction and the failure theorem](../supplements/sole-redex/SoleRedexSorted.lean) and [the pointwise return and control](../supplements/sole-redex/SoleRedexReturn.lean). The proof factors the separate product exposure through the first weak-head product. It recovers a sorting of a reduct of that product's return. The equivalence does not supply the sorting. Failure includes an actual negative typing requirement. The positive control witnesses the input conditions only.

The selected redex is the only one in the whole subject. Its annotation and the output subject are normal. Neither assertion requires a normal form for the declaration G or for the specialized assignment. The necessity direction works whenever the given system satisfies EP. The two reverse directions concern Ω⁺ for universal EP and ★ for EP in ★. They do not claim a reverse direction in every fixed signature. The closed Copies test is separate.

## Reproduction

From a clean checkout of `a7f96882f20349cebe65fda2dac42905ac9ea651` with the pinned Lean toolchain and Python 3.12, choose a fresh output directory.

```sh
bash supplements/sole-redex/replay-sole-redex.sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --output ../receipt-sole --formal
```

The first command passed twice, including in a clean clone on arm64 macOS with Lean 4.33.1. Lake completed 301 dependency jobs. [The audit](../supplements/sole-redex/SoleRedexAudit.lean) checked all 180 declarations in SoleRedex (44), SoleRedexFixed (52), SoleRedexIdentity (35), SoleRedexSorted (41) and SoleRedexReturn (8). It also checked all 316 declarations in the four imported supplements FixedRegularity (144), FixedRegularityFixed (40), ShortContext (81) and ShortContextPack (51). Only propext, Quot.sound and Classical.choice were allowed. Fresh kernel replay of SoleRedexReturn and its imports passed. The checkout remained clean.

The second command passed in a separate fresh tree with Python 3.12.5. It ran 38 infrastructure tests, audited 3,858 central declarations and replayed 612 local modules. This gate does not cover the supplement. E001 returned UNKNOWN. The research verdict remained INCONCLUSIVE.

SHA-256 under `supplements/sole-redex/`

```text
eae9793a9e0de23b039d9367e2744b711bfe2898b3571304d2f96e8a3ee14721  SoleRedex.lean
e575deaf7507b3499c8e2227e04f5f93136b3dba1bed5c1e59293b30b3a564d3  SoleRedexAudit.lean
90f5ea038727ae0542d4883196f1cf26f9b006574565e3ffed81cdbea19402bc  SoleRedexFixed.lean
ac8bb7cd922819a7df7e84cc1301efecb51ff48d88cec737af0437ff7b394063  SoleRedexIdentity.lean
f6212bc3c1b4bf9506ece919ecbe9154fd48a86aa29fee371adef9c0ef194d0b  SoleRedexReturn.lean
f1eae77163de5baee8c0115b9e89905cb08450a02691ef2d8f9e955363ad0fa7  SoleRedexSorted.lean
2ae7ac2d9678a1267dc40216c6aa2191f8947abb9d8adbb056ffdccdbe0d5948  replay-sole-redex.sh
```
