# TLCA 23 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/60653176d372e8b815ae623e50d12aff010e7cc4) · [Research issue](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122) · [Previous snapshot](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/e1e036fb5201121ecd062f9b857d49aa31ee587b)

Main includes the verified work through `9ad19941177d6dcc8b1609d7effe4cb651a38028` and supersedes the earlier draft for those results. This snapshot uses research revision `bca4aa1e66d21dce20cf253bf18cb072ee3cbb23` and selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Main includes C096 and the separate recovery supplement. Test the C097 transport argument on a dependent product whose argument stays visible, then isolate exactly where specialization can still lose sorting. Rebuild and verify the new imports and proof receipts. Historical expansion postponement remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/AxiomAudit.lean`
- `formal/FrontierResearch.lean`
- `formal/FrontierResearch/MarkedStop.lean`
- `formal/FrontierResearch/MarkedStopHide.lean`
- `formal/FrontierResearch/MarkedStopRead.lean`
- `formal/FrontierResearch/VisibleArgument.lean`
- `formal/FrontierResearch/VisibleArgumentBare.lean`
- `formal/FrontierResearch/VisibleArgumentControl.lean`
- `formal/FrontierResearch/VisibleArgumentFamily.lean`
- `formal/FrontierResearch/VisibleArgumentFinal.lean`
- `formal/FrontierResearch/VisibleArgumentLocate.lean`
- `formal/FrontierResearch/VisibleArgumentProject.lean`
- `formal/FrontierResearch/VisibleArgumentSeparate.lean`
- `formal/FrontierResearch/VisibleArgumentSwap.lean`
- `formal/FrontierResearch/VisibleArgumentTrace.lean`
- `formal/FrontierResearch/VisibleArgumentTransfer.lean`
- `formal/FrontierResearch/VisibleArgumentUse.lean`
- `formal/FrontierResearch/VisibleArgumentWitness.lean`
- `formal/audit.json`
- `research/approaches/A123.md`
- `research/claims/C097.md`
