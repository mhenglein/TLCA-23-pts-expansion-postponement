# TLCA 23 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/c46f8a715c8ede0f1ce5a7bba9d574024cee8ac6) · [Research issue](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122) · [Previous snapshot](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/d15d9582e33fa4b939c48b8d5720389b8eb45ac6)

Main includes the verified work through `559c3504ef0f1ff50857493bbbb4fff64f7e2a75` and supersedes the earlier draft for those results. This snapshot uses research revision `559c3504ef0f1ff50857493bbbb4fff64f7e2a75`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Test whether the literal loss in C113 and the permanent loss must occur at the same binder with the same argument. Check subsequent applications, then run the umbrella and fresh replay on InteriorSupply. Historical postponement remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Shared inventories and release notes may still need updating. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/FrontierResearch/InteriorSupply.lean`
- `formal/FrontierResearch/InteriorSupplyBare.lean`
- `formal/FrontierResearch/InteriorSupplyCross.lean`
- `formal/FrontierResearch/InteriorSupplyCut.lean`
- `formal/FrontierResearch/InteriorSupplyFrontier.lean`
- `formal/FrontierResearch/InteriorSupplyOrigin.lean`
- `formal/FrontierResearch/InteriorSupplyPermanent.lean`
- `formal/FrontierResearch/InteriorSupplyRetained.lean`
- `formal/FrontierResearch/InteriorSupplyRoute.lean`
- `formal/FrontierResearch/InteriorSupplySame.lean`
- `formal/FrontierResearch/InteriorSupplyStage.lean`
- `formal/FrontierResearch/InteriorSupplySupply.lean`
- `formal/FrontierResearch/InteriorSupplySurvive.lean`
- `formal/FrontierResearch/InteriorSupplyTransport.lean`
- `research/approaches/A140.md`
