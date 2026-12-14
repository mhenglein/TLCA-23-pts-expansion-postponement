# Review of the identity self-edge

14 December 2026 · [Argument](../notes/2026-12-14-identity-edge.md) · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/23914967bc89171b001cfe56db136dd221188703)

## Source review

An independent agent reviewed all 17 modules in three stages. The first two groups of proof files were unchanged by later stages. The audit and replay script grew with the module list.

* [EdgeBasic through EdgeExact](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/01007ac904ffa10f83f4c12fe48c0efd3bd37e9a). The two types H and K cannot be convertible. All quantifiers over renamings, intermediate products and ending types remain in force. Recursion on the suffix consumes two entries. The explicit list forces a test with ending type e. The two pools with a single addition each pass. At this stage no claim about all shorter lists followed from the calculation alone.
* [EdgeBind through EdgeLower](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/3122640e0bfa956685463da4d641d1f2246423e1). The observer is fresh and the proof removes it by strengthening. The cofinality condition on the assignment is separate from upper membership. Neither functionality nor uniqueness of sorts is used. For clarity on the direction of reduction, the observer domain X has an R sort and **X ↠ T**, where T is the ordinary type. It is an expansion of T. This follows directly from [expandSort](../supplements/identity-edge/EdgeExpand.lean).
* [EdgeEnv through EdgeFinal](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/23914967bc89171b001cfe56db136dd221188703). Application uses the argument's separate domain induction. The short-list bound now includes the full upper class at I. The binder recovery uses the normality of H, with the second response obtained at the narrowed annotation. The field for the failed list concerns the identity in some context. It does not assert failure for every context.

A second agent independently checked the last six modules at the final revision. The review confirmed closure of the substitution maps under extension, plugging and futures, the identity map in every R-valid context, the exact binder in a reduct and the scope of the bound. It identified the explicit use of ClosedReturn.universal and NormalTelescope.systemEP in passing to the universal question. No quantifier or capture defect was found.

### Objections rechecked

The reviewer initially read an upper entry's safety field as testing U. That would have made the variable step of [fundamental](../supplements/identity-edge/EdgeFundamental.lean) and the single lower argument in [introOfBad](../supplements/identity-edge/EdgeIntro.lean) ill-typed. The [definition](../formal/FrontierResearch/Alternating.lean) is U = F(L). Thus both uses require a lower list. The reviewer withdrew both objections after re-reading the definitions. I also compiled separate Lean checks of the two applications, the type of the projection and the direction of expandSort. The final verdict found no proof defect. The independent source review was separate from the executable checks below.

## Reproduction

Use proof revision `23914967bc89171b001cfe56db136dd221188703` built on `d99912d5b150ffbeb2b9a09e82594479561e55af`, the pinned Lean toolchain and Python 3.12. Choose a fresh output path.

```sh
bash supplements/identity-edge/replay-identity-edge.sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --output ../receipt-edge --formal
```

In a clean clone on arm64 macOS, Lean 4.33.1 completed the 229 Lake jobs with one worker. [EdgeAudit](../supplements/identity-edge/EdgeAudit.lean) passed all 169 declarations below, permitting only propext, Quot.sound and Classical.choice. It also printed the axiom sets of 89 named theorems. Fresh kernel replay of EdgeFinal with its imports passed. The clone stayed clean.

| Module | Declarations |
| --- | ---: |
| EdgeBasic | 10 |
| EdgePass | 5 |
| EdgeCycle | 10 |
| EdgeSolo | 4 |
| EdgeExact | 4 |
| EdgeBind | 10 |
| EdgeBridge | 7 |
| EdgeExpand | 19 |
| EdgeList | 16 |
| EdgeObserve | 5 |
| EdgeLower | 3 |
| EdgeEnv | 20 |
| EdgeFundamental | 5 |
| EdgeCriterion | 7 |
| EdgeLength | 6 |
| EdgeIntro | 5 |
| EdgeFinal | 33 |

The separate central reproduction passed 38 tests with Python 3.12.5. It audited 4,440 declarations and freshly replayed 714 local modules. That check excludes the supplement. E001 returned UNKNOWN. The overall research verdict stayed INCONCLUSIVE. Both checks use installed runtimes.

The later public integration of C109 added an overlapping observer argument. This revision uses the idea credited in the proof note and imports no UpperCall module. The fixed identity, its two-entry pool and the minimum at this identity are the focus of this branch.

SHA-256 under `supplements/identity-edge/`

```text
aae1deea8672be73ce8dee1d85f2572c27bc00829562a889b85436558cdd858a  EdgeAudit.lean
5c5c68dc0e94f3bb99b328caf49b1d0688c90a143f5a6f56d1b1bf6342fb74fd  EdgeBasic.lean
22200bcb51b13a3943fdaadea5588a757bd6c4b9db03ee3beb3eaeebcdc65aa0  EdgeBind.lean
c0c3a1ac5be6583468e4b45a4ffd9c8c3c24628d6a12b43fbe5868491f80c1fe  EdgeBridge.lean
39a8d11e90dc6b7f267b02b338ff236939b68b8a4f9566a2f4c36e5822bc4254  EdgeCriterion.lean
94bc0edd8a87a63a6ea7a812c396d5f5be41f8f1795c463ac4f75eb837b6742b  EdgeCycle.lean
a6349846c4042dc97c20573aa6b6cf96fdedb0cd23303e84fbdcb5cd23101c3c  EdgeEnv.lean
a3a34c2626a2883a81eac483610739f195304c2944f95ea8a5c8f48d5b1993c5  EdgeExact.lean
b56493a3358cbaf0a3089f34e693a5c73dd4d2424c057613e29003b128827014  EdgeExpand.lean
3940d813f9fdce49c53debaf801b29917c754c42c6a8f55b08039f2a5ca0de70  EdgeFinal.lean
98a238ecb55c8c82efbf384d395c1efb426a40e230776eb23a05e79a02cc298f  EdgeFundamental.lean
d9a3c655ed198363831c13fdb28a49a1c27def7539ed5e4a5c8a3060b894fef8  EdgeIntro.lean
3ccc75c6d1ad53293b80a9fb7f4d09c2b951cca9167560e88b82e277da5186b7  EdgeLength.lean
5629dd713dde5aa6dd1eae9a711ee2afc54890f9193aebb972f3df74af407dec  EdgeList.lean
085a8aae6fd6a2f54553b05bb630e0c1fe15aea3f82d052d571ee044bb5959c7  EdgeLower.lean
5fab30e20c81d8d1e6782d4d94ea7d0bf1c36a6136810de6a0d295a8bdf019ba  EdgeObserve.lean
7040797aab43c41d335dc9dede9caf61e39ac5b47c8fb10d4b7334b8c41ca110  EdgePass.lean
d72d0acb4a2f3a755977a7e38adcb8500d07763251e4399278e30b670523ebe8  EdgeSolo.lean
b9d26a74d712655af5fd52208026ea8c86fa59627a8e003218df5428a4ae4f9f  replay-identity-edge.sh
```
