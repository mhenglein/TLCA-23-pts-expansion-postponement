# TLCA 23 · Research checkpoint

14 December 2026 · [Research issue](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122) · [Earlier snapshot](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/75aed3bd408c542a9f96ea6acc4214bece1126c5)

This is an archive of work on the earlier [baseline](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/2b25a52b07aec66126562a33072f4aeab96509ea). [Current main](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/db49c797f14fe2dbbcd26aad2771f14a32b463f7) supersedes this branch for active research. The original issue was parked during the transition to exploration mode. Follow the current STATE.md and global-route issues. Keep the freeze on new Lean files and LaTeX work. Do not merge this snapshot.

## Verification and limits

C115–C117 locate failure and give repair for flat annotations. The C117 Lean tree matches the fresh replay of 5,253 declarations except for documentation. C118 is a further provisional test of nested dependencies and copying. Historical postponement remains open.

This snapshot includes work through `96b29457d91e6d650a054c19c88834bf414f3177` with 3 additional selected working files. Integration checks covered file integrity and scope. The full provisional tree has not been certified.

## Next test

Use the necessary conditions to search for a fully specified PTS and ordinary judgment with no historical derivation. Check each reduction and the exact context. Otherwise prove a general transformation.

Recheck ownership and the current default branch before resuming. Preserve later changes and keep source claims distinct from checked results.

## Files changed from the baseline

- `README.md`
- `STATE.md`
- `formal/AxiomAudit.lean`
- `formal/FrontierResearch.lean`
- `formal/FrontierResearch/PendingDomain.lean`
- `formal/FrontierResearch/PendingDomainChain.lean`
- `formal/FrontierResearch/PendingDomainCheck.lean`
- `formal/FrontierResearch/PendingDomainCopy.lean`
- `formal/FrontierResearch/PendingDomainCount.lean`
- `formal/FrontierResearch/PendingDomainEnter.lean`
- `formal/FrontierResearch/PendingDomainEvent.lean`
- `formal/FrontierResearch/PendingDomainFinal.lean`
- `formal/FrontierResearch/PendingDomainFind.lean`
- `formal/FrontierResearch/PendingDomainRepair.lean`
- `formal/FrontierResearch/PendingDomainTower.lean`
- `formal/FrontierResearch/PendingDomainWalk.lean`
- `formal/FrontierResearch/Penultimate.lean`
- `formal/FrontierResearch/PenultimateCall.lean`
- `formal/FrontierResearch/PenultimateCross.lean`
- `formal/FrontierResearch/PenultimateFinal.lean`
- `formal/FrontierResearch/PenultimateFixed.lean`
- `formal/FrontierResearch/PenultimateFrontier.lean`
- `formal/FrontierResearch/PenultimateInsert.lean`
- `formal/FrontierResearch/PenultimateLift.lean`
- `formal/FrontierResearch/PenultimateLoss.lean`
- `formal/FrontierResearch/PenultimateOpen.lean`
- `formal/FrontierResearch/PenultimateRealize.lean`
- `formal/FrontierResearch/PenultimateStage.lean`
- `formal/FrontierResearch/PenultimateStep.lean`
- `formal/FrontierResearch/PenultimateUnique.lean`
- `formal/FrontierResearch/RigidPrefix.lean`
- `formal/FrontierResearch/RigidPrefixBoundary.lean`
- `formal/FrontierResearch/RigidPrefixCarry.lean`
- `formal/FrontierResearch/RigidPrefixCover.lean`
- `formal/FrontierResearch/RigidPrefixEdge.lean`
- `formal/FrontierResearch/RigidPrefixEnv.lean`
- `formal/FrontierResearch/RigidPrefixFinal.lean`
- `formal/FrontierResearch/RigidPrefixGrowth.lean`
- `formal/FrontierResearch/RigidPrefixIntrusion.lean`
- `formal/FrontierResearch/RigidPrefixLaws.lean`
- `formal/FrontierResearch/RigidPrefixLiteral.lean`
- `formal/FrontierResearch/RigidPrefixLoad.lean`
- `formal/FrontierResearch/RigidPrefixMark.lean`
- `formal/FrontierResearch/RigidPrefixProject.lean`
- `formal/FrontierResearch/RigidPrefixRepair.lean`
- `formal/FrontierResearch/RigidPrefixRigid.lean`
- `formal/FrontierResearch/RigidPrefixRise.lean`
- `formal/FrontierResearch/RigidPrefixRoute.lean`
- `formal/FrontierResearch/RigidPrefixSite.lean`
- `formal/FrontierResearch/RigidPrefixSupply.lean`
- `formal/FrontierResearch/RigidPrefixWeight.lean`
- `formal/FrontierResearch/ThreeInputs.lean`
- `formal/FrontierResearch/ThreeInputsBoundary.lean`
- `formal/FrontierResearch/ThreeInputsCall.lean`
- `formal/FrontierResearch/ThreeInputsFinal.lean`
- `formal/FrontierResearch/ThreeInputsFixed.lean`
- `formal/FrontierResearch/ThreeInputsHead.lean`
- `formal/FrontierResearch/ThreeInputsInput.lean`
- `formal/FrontierResearch/ThreeInputsJump.lean`
- `formal/FrontierResearch/ThreeInputsOne.lean`
- `formal/FrontierResearch/ThreeInputsPack.lean`
- `formal/FrontierResearch/ThreeInputsShort.lean`
- `formal/FrontierResearch/ThreeInputsTests.lean`
- `formal/FrontierResearch/ThreeInputsVia.lean`
- `formal/README.md`
- `formal/audit.json`
- `research/INDEX.md`
- `research/approaches/A141.md`
- `research/approaches/A142.md`
- `research/approaches/A143.md`
- `research/approaches/A144.md`
- `research/claims/C115.md`
- `research/claims/C116.md`
- `research/claims/C117.md`
- `research/claims/C118.md`
- `research/registry.json`
- `reviews/pending-domains.md`
- `reviews/penultimate.md`
- `reviews/rigid-prefix.md`
- `reviews/three-inputs.md`
