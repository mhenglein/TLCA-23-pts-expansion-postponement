# Draft · TLCA 23 · Sorting after dependent substitution

14 Dec 2026, 13:28 UTC · [Coordination issue #122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122) · [Published results](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/main)

**Work in progress.** The last reviewed research commit is `8786d16e999e3927f29a06b784a09c40645aaba1`. This snapshot uses `8786d16e999e3927f29a06b784a09c40645aaba1` plus the working changes listed below, if any. Treat all additions as provisional. Use the published results for citations.

## Where to resume

Start with research/claims/C091.md and the closed-return test. Check when a first sorted return can be retained without normalization. Preserve unbounded contexts and distinguish the historical question from the refuted printed rule.

Read the latest issue comments and check ownership before editing. Compare with the latest main branch and any subsequent drafts. Work on a fresh branch. Carry forward only the intended changes.

## Verification

Run from the repository root with the project's pinned toolchain.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

These are the starting checks. Include any new modules in the relevant audit and replay them before publication. Verify the exact theorem hypotheses, record independent review and update the issue with evidence and limitations. A successful test of the base does not validate unfinished additions.

## Snapshot contents

The following files differ from the last reviewed research commit. Some modules may be incomplete or missing imports, audit entries or tests.

- `formal/AxiomAudit.lean`
- `formal/FrontierResearch.lean`
- `formal/FrontierResearch/ClosedReturn.lean`
- `formal/FrontierResearch/ClosedReturnBoundary.lean`
- `formal/FrontierResearch/ClosedReturnCall.lean`
- `formal/FrontierResearch/ClosedReturnCriterion.lean`
- `formal/FrontierResearch/ClosedReturnExact.lean`
- `formal/FrontierResearch/ClosedReturnFixed.lean`
- `formal/FrontierResearch/ClosedReturnForm.lean`
- `formal/FrontierResearch/ClosedReturnIdentity.lean`
- `formal/FrontierResearch/ClosedReturnRounds.lean`
- `formal/audit.json`
- `research/approaches/A118.md`
