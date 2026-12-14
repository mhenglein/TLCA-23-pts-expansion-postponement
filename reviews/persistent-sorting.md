# Readback and checks for persistent sorting

14 December 2026 · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Mathematical statement](../notes/2026-12-14-persistent-sorting.md) · [Proof](../supplements/persistent-sorting/PersistentSorting.lean)

The proof, audit and replay script were checked at [75d2c611](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/75d2c611c63412b4e66b25ae7cbedb56c70ac569) on [ea6ef3fa](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/ea6ef3fa6c24fd7a97c5da94fd03d8e18a344ac5). This supplement has a separate replay, outside the central import and audit lists. No registered claim or shared file changes here.

## Readback

A separate internal reader checked the Lean source and definitions without running the build. The reader found no error in these quantifiers or uses of the imported results. This was an internal source review only.

* `universalGone` concerns Ω⁺, `SingleStep.gone` concerns Q, and `singleGone` concerns EP in ★ alone. The length parameter in each is a strict lower bound. The universal statements use the existing transfer across universes.
* `Diverges` quantifies over **all** compatible reducts, including reductions inside annotations. A subsequent step can occur in function position. Only the displayed W to C step is asserted to contract at the root. Ordinary subject reduction and reflection of lambda heads justify `atProduct`.
* `Recover` permits zero steps and an arbitrary assignment. `Loss.unrecoverable` strengthens this property using closedness of C alone. The ordinary typing of C follows from W. The witness d W acquires type C by reducing its assignment.
* In `fixedLoss`, failing cofinality selects a reduct V below which no sort occurs. Any R typing farther down would have an ordinary sort at the same subject, so `ProductHead.someSort` would give an R sort there. No R subject reduction principle is used.
* The pointwise test needs the typings of X and Y and their conversion in the construction direction. Extraction does not need them. The restriction to incomparable squares uses the original P premises and a Q answer. The two controls separate failure of the conclusion from failure of the input.
* Early suggestions to infer cofinality from the indexed stages or to infer absent R sortings from an infinite path were discarded. The [stage theorem](../formal/FrontierResearch/PairWitness/Stages.lean) gives each named stage an R sorting. Arbitrary reductions require another argument. Normal retyping at a specified sort also requires an R sorting at some sort in its hypotheses.

## Checks from clean clones

Run from the repository root. The output directory for reproduction must be new and outside the checkout.

```sh
bash supplements/persistent-sorting/replay.sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --output ../receipt-75d2c61 --formal
```

| Scope | Result |
| --- | --- |
| Lean 4.33.1, arm64 macOS, clean clone of 75d2c611 | PASS. Built 253 dependency jobs and compiled the supplement. |
| [Axiom audit](../supplements/persistent-sorting/Audit.lean) | PASS. All 65 module declarations, including generated declarations. Only propext, Classical.choice and Quot.sound allowed. The seed uses propext and Quot.sound. |
| Fresh kernel replay of PersistentSorting and its imports | PASS. The temporary module was compiled from source for this run. |
| Independent clean-clone reproduction with Python 3.12.5 | PASS for infrastructure, 38 tests and the repository gate. |
| Central formal check | PASS. 3,155 named declarations audited and 506 local modules replayed. This check alone omits the supplement. |
| E001, the existing pair-witness diagnostic | UNKNOWN. Its own checks passed with limit 5,000 per closure. Overall research status INCONCLUSIVE. |
| General EP or a witness of failure | OPEN. Neither control is such a witness. |

The supplement proof SHA-256 is `86c71826adc87d1d4077378a03d1e25adb2ac80d5d50ea24dfdd172472fd146d`. No random trials or bounded absence tests are used in the proof.
