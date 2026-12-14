# Review of recovery at two binders

14 December 2026 · [Proof note](../notes/2026-12-14-joint-check.md) · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Checked tree](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/85340cc4e067956dbcbb72c931b125946b9f15c5)

## Checks

An independent reader reviewed all five new proof modules read-only. I checked the hypotheses, compared the integrated sources with the released branches and ran the builds and fresh kernel replays. No material defect was reported.

* The proof of transfer uses cofinal sorting at some label at each request. It makes no finite selection. A changed self-loop at (1,0) defeats a strict rank and can coexist with the impossibility of every loss.
* The first call's product assignment may have reduced several times. The proof of literal recovery uses reflection and the reduction from the intermediate domain back to X. The weaker conclusion permits any sorted reduct of X.
* Peeling the two-binder assignment means applying to b. It never assumes that a subject contraction preserves R. Both equivalences use C064 only in the direction that obtains universal EP from the restricted test. In the other direction EP supplies the requested assignment below the ordinary target.
* The explicit comparison failure still has a positive reply to the historical question. Requiring the unchanged source domain is too strong. The general question with reduced assignments remains open.

The preflight used the following seven released proof trees combined in a separate checkout. I checked by Git diff that their supplement contents matched the subsequently published [public base](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/c46f8a715c8ede0f1ce5a7bba9d574024cee8ac6). The new commit starts from that public base. It changes only `supplements/joint-check/`.

| Supplement | Revision |
| --- | --- |
| identity-edge | [4e304761](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/4e304761791b8b1067853d9f37ffe52b9dc7decd) |
| identity-probe | [6ff6f891](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/6ff6f891bfe9098deda246adfc4e549b4b6e3509) |
| closed-world | [a0a94231](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/a0a9423192d0e056370a7b003e3d6a5de0319fdd) |
| identity-head | [5243af33](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/5243af33558c9d0f3a4db4b27dfbacb71550c5ab) |
| sort-lift | [cb78176d](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/cb78176d40954e5e95e8c88d6c9815a8f48d5203) |
| sort-marker | [ded384ef](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/ded384ef5fdde6fff06141f53ed496bf7df77dc3) |
| domain-lists | [dfe1d760](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/dfe1d7609a45061c4f30cb86b7a5fc6993691426) |

## Reproduction

Use `85340cc4e067956dbcbb72c931b125946b9f15c5` with the pinned Lean toolchain, Python 3.12 and a new output path.

```sh
bash supplements/joint-check/replay-joint-check.sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --output ../receipt-joint --formal
```

The first command passed in a fresh GitHub clone on arm64 macOS with Lean 4.33.1 and 509 Lake jobs. It compiled the seven supplements and their audits together in a new temporary directory. Across all eight audits there were **1,111 declarations in 82 distinct proof modules**. IdentityProbe and IdentityHead repeat checks of dependencies from IdentityEdge and ClosedWorld. Each shared module counts once. [JointAudit](../supplements/joint-check/JointAudit.lean) checked all 34 new declarations against the allowlist propext, Quot.sound and Classical.choice and printed dependencies for 30 results. Fresh kernel replay of JointCriterion passed. The clone stayed clean.

| Module | Declarations |
| --- | ---: |
| JointTransfer | 5 |
| JointCompare | 4 |
| JointBoundary | 7 |
| JointLambda | 9 |
| JointCriterion | 9 |

The separate central reproduction passed 38 tests on Python 3.12.5, audited 4,949 declarations and freshly replayed 818 local modules. It excludes the supplements. E001 returned UNKNOWN and the central research result stayed INCONCLUSIVE. Both checks used installed runtimes.

SHA-256 under `supplements/joint-check/`

```text
0804a2c4586f635641e24b38a513701823fa5cfe7394b0c0288d0605aaf4ab6b  JointAudit.lean
c71fccc30a693c627b77a26f8b8bbf9ee603dfbdafd9991ffb4284c25f43a26e  JointBoundary.lean
374395cc4f825940f8dde7753d4c6a7f99f9c8b31b43cd10dbd93d3209f47a5d  JointCompare.lean
f58bd40ce4619ea2b8de5f2bc8de955299e870fd51eb1694505b84d32b1f880b  JointCriterion.lean
91c620c248b984ab6f3218e3adcd1e158a23197e08dad2477b94828d080f0b3b  JointLambda.lean
8960c6b76b123b9fc6db19ec98a90000874deaaadb51a621a8c74c58605cb65a  JointTransfer.lean
95f60c78b78631d22aa97653fce31b6f959d84245ae306559a3a80dbdc50cb3f  replay-joint-check.sh
```
