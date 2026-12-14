# TLCA 23 · Research checkpoint

14 December 2026 · [Main baseline](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/fdbe9c2b93e328f01f819db24cb8c1fcd7d70568) · [Coordination issue](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122) · [Previous snapshot](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/fe42afa93e10ac39e97673d1fb525b20df239bc1)

Main now includes work through `134f9388d7aad134087db27e0406775b1df8e78f` and supersedes the earlier snapshot for that work. This draft uses source revision `46d4c322aeb421e9984cb848fd2f90b2c604cc67` and selected files listed below. Cite the published results on main. Treat later additions as provisional.

## Where to resume

Review C094 and the open-codomain descent following C093. Check the distinction between a missed sort in ★ and a conflict in a general specification. Compare the exact formal tree with the fresh replay and test whether the descent can terminate. The finite checker on main screens just one sufficient condition.

## Verification

Check the latest issue, ownership and main before editing. Start with the pinned tools in a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

The baseline was checked separately. This draft was checked for file integrity only. Check for missing imports, ledger entries and tests. Verify the exact hypotheses and complete the relevant replay or proof review before integration. Carry only reviewed changes to a fresh branch from main and keep RESUME.md off main.

## Differences from main

- `README.md`
- `STATE.md`
- `formal/AxiomAudit.lean`
- `formal/FrontierResearch.lean`
- `formal/FrontierResearch/DependentSpine.lean`
- `formal/FrontierResearch/DependentSpineBuild.lean`
- `formal/FrontierResearch/DependentSpineChain.lean`
- `formal/FrontierResearch/DependentSpineFork.lean`
- `formal/FrontierResearch/DependentSpineIdentity.lean`
- `formal/FrontierResearch/DependentSpineInfer.lean`
- `formal/FrontierResearch/DependentSpineLoss.lean`
- `formal/FrontierResearch/DependentSpineRecord.lean`
- `formal/FrontierResearch/DependentSpineRoute.lean`
- `formal/FrontierResearch/DependentSpineSite.lean`
- `formal/FrontierResearch/DependentSpineStock.lean`
- `formal/FrontierResearch/DependentSpineSub.lean`
- `formal/README.md`
- `formal/audit.json`
- `research/INDEX.md`
- `research/approaches/A120.md`
- `research/claims/C094.md`
- `research/registry.json`
- `reviews/dependent-spines.md`
