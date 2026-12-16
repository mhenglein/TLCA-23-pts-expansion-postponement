# Historical EP and the later identity examples

16 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137) · [Released extension](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7759387391)

Main reference [ae84370](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/ae84370e6325ee8a3839ac13d66cf969cb822cd1) at `ae84370e6325ee8a3839ac13d66cf969cb822cd1`. This extends [the previous draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/da50263e9cf7950546735a45e64e96bed1c98ac8) with the [identity follow-up](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/717cdc8f4ff8589a53d4cc5409518cf55ddc77f5). It retains the original assignment through `8c8ac62db89e17ae165e1335ef93595af08b90aa`.

[Main supersedes the search for a universal proof](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/ae84370e6325ee8a3839ac13d66cf969cb822cd1/README.md). It includes the independent refutation for the traditional abstraction rule. The paired counterexample passed a fresh Lean replay with ten imports. External review remains welcome. No restart is needed.

## Separate draft extension

[The identity examples](notes/overnight-identity-r2.md#131-one-bare-operand-in-a-fully-normal-subject) investigate normal subjects, hidden uses and the rank of a proof. Sections 133 and 134 are informal inductions pending independent review. The archive preserves the released note and [experiments](experiments/overnight-identity-r2/) at the revision above. Earlier open statuses in the notes are historical.

All six Python controls and 46 infrastructure tests passed here. The [six Lean inputs](notes/overnight-identity-r2.md#122-regenerating-the-checked-inputs) regenerated with the recorded hashes. This archive check did not run those inputs through Lean. The independent replay on main covers the paired example only.

## Next review

Check the projection in (133), the normality argument and the auxiliary rank-zero derivations. Replay the three-step and bare examples against their matching imports before treating them as independently verified. Preserve the exploration freeze and keep the pre-reset library and this resumption file off main. Do not merge the draft wholesale.
