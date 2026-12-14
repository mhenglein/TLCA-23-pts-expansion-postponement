# Review of the head test at the identity type

14 December 2026 · [Argument](../notes/2026-12-14-identity-head.md) · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/5383aebf00832dca76c1b1bfeb8168dae785d49c)

## Scope and readings

Two readers independently reviewed the source in separate groups, without editing or running builds. I checked the statements and ran the verification below.

* [IHeadGeneric through IHeadOriginal](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/fd38b2a34af73259ab2646dd308f459cad7f8d44). The first reader checked reflection from a product, the ordinary assignment of the generic call, both lower tests, the order of context concatenation, strengthening and the use of the closed criterion and C109. The reader initially questioned the argument to `(g w).empty` in IHeadOriginal. [Test.empty](../formal/FrontierResearch/Spines.lean) has already supplied the empty list and yields Handles. Its next argument is a reduction request. The reader withdrew the objection after checking the definition. The four modules are unchanged at the final revision.
* [IHeadExact through IHeadFinal](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/5383aebf00832dca76c1b1bfeb8168dae785d49c). The second reader checked inversion through weakening, the reductions of both annotations, stopping on raw terms, substitution reflection and the fresh versus old head split. The fixed head for open terms permits a list varying by substitution. The conclusion for closed terms quantifies over every pair, every finite suffix and every reduct. It constructs one infinite weak-head sequence from each such reduct. It does not quantify universally over all strategies. This review covered the five files in the working tree before their commit, with the first four modules as base.

Neither reader found a remaining material defect. In particular an ordinary closed i:H can be used in the exact syntactic theorem, but the implication to EP also needs lower membership. The negative conditional does not imply that such a closed lower term exists. The claims use the common mixed-rule hypothesis, the universal transfer at a fixed universe level and the separate instance for ★.

## Reproduction

Use revision `5383aebf00832dca76c1b1bfeb8168dae785d49c` based on [the closed-world proof](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/15ea16505f9ab9895c3aa948b94191a2abc47a99). The latter is included in this history. With Python 3.12, the pinned Lean toolchain and a fresh output path, run from the repository root.

```sh
bash supplements/identity-head/replay-identity-head.sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --output ../receipt-head --formal
```

A clean GitHub clone on arm64 macOS passed the first command with Lean 4.33.1 and 486 Lake jobs. [HeadAudit](../supplements/identity-head/HeadAudit.lean) checked all 107 new declarations plus all 227 declarations in the shared closed-world modules. Only propext, Quot.sound and Classical.choice were permitted. It printed dependencies of 62 named results. Fresh kernel replay of IHeadFinal passed and the clone stayed clean.

| Module | Declarations |
| --- | ---: |
| IHeadGeneric | 15 |
| IHeadLower | 9 |
| IHeadLift | 4 |
| IHeadOriginal | 7 |
| IHeadExact | 5 |
| IHeadStop | 37 |
| IHeadCases | 9 |
| IHeadDiverge | 9 |
| IHeadFinal | 12 |

The separate repository reproduction passed 38 tests under Python 3.12.5. It audited 4,641 central declarations and replayed 757 modules. It does not check the supplement. E001 returned UNKNOWN and the overall verdict stayed INCONCLUSIVE. Both procedures use installed runtimes.

SHA-256 under `supplements/identity-head/`

```text
e5960e8b73dbf3c9b8860fb76598ef7686dab8d0037d0a5832ec2d2d09f3188e  HeadAudit.lean
3d625484c2f50c8db4bd55370ec602d5871cb64fc0735a32633b6120e75e62b8  IHeadCases.lean
69e559a51721c2162d4822c252f3ae4ac085722ce8d620a5f33021ea42252cc0  IHeadDiverge.lean
55b68ea0b88ae77a786acebf51a23c7c53de50342559718e17789c9761c4aa5c  IHeadExact.lean
e84d1905ba32cd0c6a0a0b7143db09b190c11444566f3a23898b89a0ddecdee2  IHeadFinal.lean
ef3629937c7896c973736993331f5fbf492355d0888e9a352baa429c945f8608  IHeadGeneric.lean
a4dd9a030a232a35fad0b1572167c46786662f1c8b78ca97296737544a716ca9  IHeadLift.lean
01a09118f03175405183a2abd95031f4f7c0502cc505ffdd17be09ea1144e147  IHeadLower.lean
9fa48672aabd7d94825b75a2a65576839b5bb6a783e5eb26fe7731cb8d2ed6db  IHeadOriginal.lean
58188bef7471bcbb4941df4569bc69a949a36ab83ea3a66d943e1f660b6426ec  IHeadStop.lean
729e8881e134dbf96901bd9ec35c6c3cfc999845ec9d7ad41bd26026487cd891  replay-identity-head.sh
```
