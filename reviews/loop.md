# Checking the obstruction to selective descent

13 December 2026 · [Statement and proof](../research/claims/C018.md) · [Sources](../sources/README.md#a-looping-family-as-a-test-for-induction)

## Independent reading

The reviewer read the actual relation and the five affected modules at [6ec8f7f](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/6ec8f7fe7f7c20d1ff587b34e58a59cf3149446b). They checked Delay.P, the R rules, the soundness of the checker and the kernel equality witnessing acceptance at fuel 28. Both head computations hold uniformly in their arguments. Updating the left and right terms gives the next unfolding without identifying the two stages. The reviewer checked the use of confluence and the rigidity of the variable and identity in LoopTest.expose. The argument needs no assumption of typability for arbitrary later stages.

They accepted that LoopTest.progress supplies a successor for every decoration in the three states and that accessibility induction rules out all choices. There was no substantive dissent. They recommended distinguishing Jump.Covered from MarkedEP.Covered and emphasizing that the particular judgment has an R proof. The obstruction applies to the hypothesis of MarkedEP.ofSelective. It has no negative conclusion about EP.

## Integration and verification

The extra sorted move in Jump.Down uses the same binder and the initial rule, an actual reduction of the stored subject, a marked reduction and a new decorated sorting at the original sort. In the loop proof each such move uses the current introduction. In the positive proof these are exactly the data supplied by Decoration.follow. The original interfaces of C017 now use Jump.accessible. No earlier statement or axiom set was weakened. Checked the application domain join and the two context arguments against the earlier version.

After the read-only review revision we added Certify.negative, a rejection test with a separate proof of impossibility by ordinary generation. This did not change the preceding definitions or proofs. We read back the amended module and the 20 new audit entries. A first targeted build misspelled Reflection and did not complete. The corrected target, the complete build, the audit and independent clean replay all passed.

From [078c3b7](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/078c3b7d02a9446fccc01435046eb25b7ece87f2) ran `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal` with a distinct output directory. Fresh source checkout on macOS arm64, Python 3.12.5 and Lean 4.33.1. All 35 infrastructure tests, 207 exact declaration audits and kernel replay passed. No registered search experiment was run. Positive acceptance of the initial term and the rejection control were evaluated in the kernel. The induction on accessibility has no fuel bound. No external proof package was imported or run.
