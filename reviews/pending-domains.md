# Review of pending calls in a fixed context

14 December 2026 · [A144](../research/approaches/A144.md) · [C118](../research/claims/C118.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Readback and independent review

* A walk witnesses both a single beta contraction and a marked parallel step at each pair of consecutive endpoints. Its construction does not require that these contract the same label. Reflexive walks are allowed. The mark theorem gives preservation of each actual R sort.
* The subtraction in drop is total on indices. Only raised terms and reducts of raised terms are used for the inverse law. Rejection reflects through the section. The argument never discards a declaration in a typing derivation. Lifting a walk under a pending redex changes just its domain. An independent annotation remains independent when raised. A dependent occurrence remains dependent by reflection along the retraction.
* In the absence of the dependent alternative, the endpoint still rejects and cannot reach that alternative. Iteration on the subtype of walk endpoints therefore needs no uniform bound. Pending depth counts distinct redexes entered through domains. Strict growth in both count and weight follows at the chosen endpoints. Neither measure is monotone on intermediate steps.
* Copying counts every variable occurrence, including underneath further binders and in types. Flatness excludes uncovered arguments even there. Safe tests all reducts and suffices without a typing premise on the tested domain. The typed example uses the C089 mixed rules. The loop has only a raw conclusion.
* An independent read-only review found no gap and stressed the scope of the existential witnesses. The dependent site need not cause the initial refusal. The two events can have distinct sites and decompositions. The review also suggested joining assignments to transport the original refusal, which is separate from this claim.

## Verification

Proof commit `96b29457d91e6d650a054c19c88834bf414f3177`, formal tree `0066d844902640a05c36659f710bc351f482489b`. The single-worker umbrella build passed. Of 62 new theorem audits, five report no axioms, four just propext, 20 propext and Quot.sound, and 33 also Classical.choice. No new axiom was introduced.

Lean 4.33.1 via `python3.12 scripts/check_formal.py` passed with 5,315 audited declarations and fresh kernel replay of 893 local modules. The registry build and check and all 38 Python 3.12.4 infrastructure tests passed. Clean reproduction is reported on issue 122. These checks concern the dedicated branch. Main switched to exploration mode during this checkpoint. This record closes the local work and does not change the freeze or the Global Attack Board on main.
