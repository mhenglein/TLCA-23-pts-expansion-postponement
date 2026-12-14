# Review of the single-use identity test

14 December 2026 · [Argument](../notes/2026-12-14-identity-probe.md) · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f0c2afb2f5016cad74d96ac40ec422281f6acadf)

## Source checks

Two independent agents split the eight proof modules at the proof revision. Neither reported a logical defect. These were source reviews, separate from the executable checks.

* **ProbeData, ProbeShape, ProbePositive and ProbeAlign.** The reviewer checked the C109 import, the scope of the mixed rules and the exact introduction of k. The empty list recovers cofinal sorting from C109's stronger fixed sort. The frozen variable head confines reductions in k to the shifted arguments. The zero-use proof pulls a reduction back only after dropping the unused index. The alignment uses a common domain below the original T. Its new sort can differ from the old one. Confluence transports the existence of a lost request to the new call.
* **ProbeSteps, ProbePeel, ProbeLoss and ProbeFinal.** The reviewer checked the four early cases, the split at the literal call and the direction of both implications for lost endpoints. Each early case admits three independent reductions. Failure at the fixed sort e is distinct from the absence of any typing on any descendant. The latter holds at a later request. The edge characterization uses one particular identity in some context. The universal and one-sort statements use separate specializations.

I checked the sources of [C109](../formal/FrontierResearch/UpperCallFinal.lean), [the bridge](../supplements/identity-edge/EdgeBridge.lean) and [the edge](../supplements/identity-edge/EdgeCycle.lean) against the statements. In particular the proof deriving failure of the identity test starts with a loss already in Input. It does not infer loss of all possible assignments from failure at a single sort. The identity test is an equivalence with EP failure under the stated rules. No instance of such failure is supplied.

## Reproduction

Use proof revision `f0c2afb2f5016cad74d96ac40ec422281f6acadf` on [the combined base](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/537624c16df09b57e50a5b85c298b5441b8b2d4c). This base brings the identity-edge supplement together with C109 and C110. The replay script uses the first seven Edge modules, through EdgeBridge. It does not import EdgeLower or EdgeFinal.

```sh
bash supplements/identity-probe/replay-identity-probe.sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --output ../receipt-probe --formal
```

In a clean clone on arm64 macOS, Lean 4.33.1 completed the 486 Lake jobs. [ProbeAudit](../supplements/identity-probe/ProbeAudit.lean) checked all 50 declarations in the seven shared modules and the 82 listed below. Only propext, Quot.sound and Classical.choice were permitted. The audit printed the axiom sets of 35 named theorems. Fresh kernel replay of ProbeFinal with its imports passed. The clone stayed clean.

| Module | Declarations |
| --- | ---: |
| ProbeData | 20 |
| ProbeShape | 6 |
| ProbePositive | 2 |
| ProbeAlign | 4 |
| ProbeSteps | 14 |
| ProbePeel | 5 |
| ProbeLoss | 4 |
| ProbeFinal | 27 |

The separate central reproduction with Python 3.12.5 passed 38 tests. It audited 4,641 declarations and freshly replayed 757 local modules. It excludes the supplement, which has its own replay above. E001 returned UNKNOWN and the research verdict stayed INCONCLUSIVE. Both checks used existing installed runtimes. Use a fresh output directory on each run.

SHA-256 under `supplements/identity-probe/`

```text
e528c4fe69ce8c0f8ae4d2a846437c9a55fcb05f4abef230bfa5ab05acfd0e84  ProbeAlign.lean
a909ed603e361869fcf448187583aad7d16774cc38cf24c8af569ebedaffe5bb  ProbeAudit.lean
747faad34614a46eab93db37ed24ca1616ae5eec37ad7a1974b1ba9a8425c2d8  ProbeData.lean
e0ef2d38b2d4e9dbc3cd3700352c68b4f6cbefe416c6b34d72677f1334ca6529  ProbeFinal.lean
60de096736203983a69d6a060409362b8605e17491b4f0680e8e7356f020c909  ProbeLoss.lean
eaa7bdbbdeaa36b5317cc6577cb66970c120ba399728e8e0cf599eef20590251  ProbePeel.lean
f80ea53b92a504b0b476576a1378313065d5a8f50c5ffd01d8056a48c5fab6cf  ProbePositive.lean
588920e21d960b8611babf11f57cd8366a0e5b3c7e5ac2057c7308bdf18edaa4  ProbeShape.lean
e85d24e43971c55df0a7818c014eac88f994cc4f8c231cca3e36e3e5993b0a2b  ProbeSteps.lean
0d61acfb3310db370736b616fbfa63990a8492607d9352a5cfca8831d941b14f  replay-identity-probe.sh
```
