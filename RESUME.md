# TLCA 23 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/6757ba785b558286b4268f26b81c0938ccb40c96) · [Research issue](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122) · [Previous snapshot](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/deb7490f636005c2e6650ee54a1823a6bf52538e)

Main includes the verified work through `46d4c322aeb421e9984cb848fd2f90b2c604cc67` and supersedes the earlier draft for those results. This snapshot uses research revision `46d4c322aeb421e9984cb848fd2f90b2c604cc67` and selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Test whether changing a single sorted declaration suffices to propagate the missing sort from C094. Preserve the distinction between failure at a specific input and some failure on a path. The separate loop supplement on main excludes the named example only.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/FrontierResearch/SingleChange.lean`
- `formal/FrontierResearch/SingleChangeBoundary.lean`
- `formal/FrontierResearch/SingleChangeCriterion.lean`
- `formal/FrontierResearch/SingleChangeFeed.lean`
- `formal/FrontierResearch/SingleChangeLocate.lean`
- `formal/FrontierResearch/SingleChangePack.lean`
- `formal/FrontierResearch/SingleChangeRestrictions.lean`
- `research/approaches/A121.md`
