# TLCA 23 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/d99912d5b150ffbeb2b9a09e82594479561e55af) · [Research issue](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122) · [Previous snapshot](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/3d13838c96e0b5209efea71988951d424572a9b3)

Main includes the verified work through `73ee8b307f8526f1df3d5101dfeb5ab94b25997a` and supersedes the earlier draft for those results. This snapshot uses research revision `73ee8b307f8526f1df3d5101dfeb5ab94b25997a`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

The single predicate and sole redex criteria are on main. Check whether a normal counterexample needs multiple uses at unstable types. Audit the PredicateUse files before relying on this route. Historical postponement remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/FrontierResearch/PredicateUse.lean`
- `formal/FrontierResearch/PredicateUseApplication.lean`
- `formal/FrontierResearch/PredicateUseBoundary.lean`
- `formal/FrontierResearch/PredicateUseCount.lean`
- `formal/FrontierResearch/PredicateUseCover.lean`
- `formal/FrontierResearch/PredicateUseLinear.lean`
- `formal/FrontierResearch/PredicateUsePacked.lean`
- `formal/FrontierResearch/PredicateUseScope.lean`
- `formal/FrontierResearch/PredicateUseShare.lean`
- `formal/FrontierResearch/PredicateUseSharp.lean`
- `formal/FrontierResearch/PredicateUseType.lean`
- `research/approaches/A134.md`
