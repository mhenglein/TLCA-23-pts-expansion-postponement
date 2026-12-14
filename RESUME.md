# TLCA 23 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/7648ebaaeb178eff54c31d3482d3ce03c269c659) · [Research issue](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122) · [Previous snapshot](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/b70dca566561ede9f8311ddf6916ec27aecc2731)

Main includes the verified work through `05e870ffe40ef40f4b77f1c7bee39c91180f2d01` and supersedes the earlier draft for those results. This snapshot uses research revision `05e870ffe40ef40f4b77f1c7bee39c91180f2d01`. This draft now matches the published research. Earlier work is preserved in the branch history.

## Where to resume

C104 leaves nonnormalizing declarations open. Check whether a lost assignment with no normal form can be reduced to a normal witness. The prescribed losses are conditional.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

The previous draft is superseded by main. Only this resumption note differs.
