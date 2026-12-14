# TLCA 23 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/d1704d39da52a4e20bf44ffcd5f4c02a5a76221a) · [Research issue](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122) · [Previous snapshot](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/43de14b6214c89f99948d21cf745f67e6020b923)

Main includes the verified work through `2b0a4ffe2d67b74862069f9bc8be6ab9597ef11f` and supersedes the earlier draft for those results. This snapshot uses research revision `2b0a4ffe2d67b74862069f9bc8be6ab9597ef11f`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Verify the readback of several dependent actuals after a domain change. Check the assumptions on each substitution and rerun the central audit and the separate binder-capture replay. Historical postponement remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/FrontierResearch/DependentRead.lean`
- `formal/FrontierResearch/DependentReadApply.lean`
- `formal/FrontierResearch/DependentReadChain.lean`
- `formal/FrontierResearch/DependentReadInputs.lean`
- `formal/FrontierResearch/DependentReadMap.lean`
- `formal/FrontierResearch/DependentReadPack.lean`
- `formal/FrontierResearch/DependentReadPass.lean`
- `formal/FrontierResearch/DependentReadProject.lean`
- `formal/FrontierResearch/DependentReadRecord.lean`
- `formal/FrontierResearch/DependentReadReturn.lean`
- `formal/FrontierResearch/DependentReadShift.lean`
- `formal/FrontierResearch/DependentReadTrace.lean`
- `formal/FrontierResearch/DependentReadUse.lean`
- `formal/FrontierResearch/DependentReadWatch.lean`
- `research/approaches/A137.md`
