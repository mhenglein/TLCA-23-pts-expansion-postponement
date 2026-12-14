# Review of domain lists and double applications

14 December 2026 · [Proof note](../notes/2026-12-14-domain-lists.md) · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Checked tree](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/dfe1d7609a45061c4f30cb86b7a5fc6993691426)

## Source checks

Two readers independently reviewed three parts of the source read-only. I ran the builds and replays and checked the statements against [the historical problem](../research/problem.md). Neither reader reported a material proof defect.

* [Domain lists](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f20d11860c4739ed9d1aec3eee57693f0464d17b). The first reader checked the transport back under an unreduced binder, the recorded R domain typings, and the ability to use either sort on the outer annotation. An R formation of the alternative literal product would contradict failure of comparison. Absence of that formation is necessary at the selected site. It is insufficient for a counterexample.
* [Written subterms](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/dc1259723c69970c6aa697d56fc913897bf8bf9a). The second reader checked the change making constantTerm public, literal depth under R reductions, the substitution at calls and the descent by term size. The intermediate Within witness stores a path and shape only. Hit retains the actual binder context and the two sortings with the failure at its final double application. The sort labels can change during descent. The equivalence concerns literal sort recovery.
* [Table](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/dfe1d7609a45061c4f30cb86b7a5fc6993691426). The first reader checked the two axioms and three rules, the changed second input of 001 and 011 against 000, and the absence of 010. This gives a changed self-loop for the [separate graph](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/8d248070df9719f105b07d15e6df432668ce5afd). The graph calculation here is by hand. DomainTable checks the three older controls and the two assignments of the same closed call directly in Lean.

Only the implication from AxStable to CompatibleLists is proved in general. Failure of several tests on one example does not order them all by strength. The result excludes C085 Conflict for this table, leaving Gone and AtLambda.

## Reproduction

Use revision `dfe1d7609a45061c4f30cb86b7a5fc6993691426` based on [d1704d39](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d1704d39da52a4e20bf44ffcd5f4c02a5a76221a) with the pinned Lean toolchain, Python 3.12 and a fresh output path.

```sh
bash supplements/domain-lists/replay-domain-lists.sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --output ../receipt-lists --formal
```

The first command passed in a clean GitHub clone on arm64 macOS with Lean 4.33.1 and 143 Lake jobs. It compiled Recovery, CloudPilot23 and CofinalSort from that tree. [ListsAudit](../supplements/domain-lists/ListsAudit.lean) inspected all 226 declarations in the eight proof modules, allowing only propext, Quot.sound and Classical.choice. It printed dependencies for 54 named results. Fresh kernel replay of DomainTable passed. The clone stayed clean.

| Module | Declarations |
| --- | ---: |
| DomainPaths | 43 |
| DomainReplay | 16 |
| DomainSite | 24 |
| DomainLocate | 8 |
| DomainSpine | 37 |
| DomainPeak | 40 |
| DomainDouble | 32 |
| DomainTable | 26 |

The separate central reproduction passed 38 tests on Python 3.12.5, audited 4,641 declarations and freshly replayed 757 modules. This excludes the supplement. E001 returned UNKNOWN and the central research result stayed INCONCLUSIVE. These counts describe the checked revision above. Both checks used installed runtimes.

SHA-256 under `supplements/domain-lists/`

```text
10e9e9977123d7e7089f195071cddb382297e1fe5f2e20b74a360af50a91aee7  DomainDouble.lean
ffb2e07146b0560573982311bf262ab921aa4ff771023b4cdab6387e0ab9e7fd  DomainLocate.lean
284c5023b6140d18745a72700c099408c5394897aeb70c69d65ea78f257a96b0  DomainPaths.lean
a566fca821cb7bf38656a217fce030dab609342febbc36707a730876aa95167b  DomainPeak.lean
c966192d007deb570ee07cc97e7a882bb8cf1e8c32c203457999a0a5c30c7928  DomainReplay.lean
74fe8b8aa863b5b33e45bca996e3e357f56d784afabf158e60ed95e83117eeb5  DomainSite.lean
d8f72d445b46dd8f4ad929b8681f6dfd599aca398231e2ccf18953dc60d6627e  DomainSpine.lean
c393a09c441a32d118e241dc5b2b6c295c4aecbf05c509da79b7ca1cc8e97575  DomainTable.lean
08a6b43248907006bb97a4039e679fc681c94b35658277c3e8ccb62155e44428  ListsAudit.lean
b8fe85a6b65f18fce80c05addde2fb590d4d4dffc880d265df15639695b65f06  replay-domain-lists.sh
```
