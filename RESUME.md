# TLCA 23 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/2402676c81124015e9f11ac151267b94da124b0c) · [Research issue](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122) · [Previous snapshot](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/bcff3ea355b16bf69c4a03044b5cf9fc682da08c)

Main includes the verified work through `2b3589aaaf86db14819d8ca3c3f2d8fe85165cc1` and supersedes the earlier draft for those results. This snapshot uses research revision `2b3589aaaf86db14819d8ca3c3f2d8fe85165cc1`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

C100 and the one-variable criterion supersede the earlier draft. Check A127 on a final dependent call with normal domain and result admitting no product reduct. Replay the LastCall modules and verify the application to C100. The delay statement assumes failure. Determine whether the fixed normal term can ever lose every reduction-only type in a one-variable context. Check the distinction between a finite delay and permanent loss.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `research/approaches/A127.md`
- `formal/FrontierResearch/LastCall.lean`
- `formal/FrontierResearch/LastCallTyping.lean`
