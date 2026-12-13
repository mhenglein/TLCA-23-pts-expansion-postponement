# Publication and branch review

13 December 2026 · [Issue 56 and final GitHub readback](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/56) · [Main before cleanup](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/9b9839a9f1b49629c4e8578805b0512211cc40e0) · [Papers](../README.md#working-papers)

## What reached main

- All 55 previous work branches had the same local and remote tip, each an ancestor of `9b9839a`. The [work ledger](../STATE.md) and [research index](../research/INDEX.md) retain the attempts, counterexamples, limitations, open questions and proof evidence.
- Reviewed the issue claims and handoffs. [Issue 54](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/54) closed after [research](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/actions/runs/49120075020) and [formal checks](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/actions/runs/49120075106) passed. That completes the direct-call proof. [Q036](../research/questions/Q036.md) and [Q038](../research/questions/Q038.md) stay open. No pull requests were present.
- Checked branch references in the repository, jobs, links and issue history. The papers point to commits. No open work depended on an old branch. Checked all 55 linked checkouts for locks, tracked, staged, untracked and ignored files and submodules. The only ignored files were disposable Lean build outputs and Python bytecode.
- Rechecked tips and ancestry, removed those 55 clean worktrees and merged branches, and deleted their matching remote heads in one atomic push. The remote then listed only main at the same commit. The original checkout and the active publication checkout remained. No tag, stash, unmerged commit or local source file was removed.

## Paper and proof checks

[Issue 55](latex.md) published the ten editable papers at [0816011](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/0816011ac5d1532cbbdb17032029c10539645dce). The source, style, build and PDFs are unchanged. The [paper guide](../paper/README.md) indexes the articles. There was no separate Markdown paper or Markdown-generated reading copy. The old ReportLab scripts document earlier reviews and write only to ignored scratch output.

Repeated the [clean build and byte comparison](latex.md#clean-build) from `9b9839a` with Tectonic 0.17.0, Python 3.12 and a single worker, with 120 seconds per paper. All ten PDFs matched. The [54-page inspection and link results](latex.md#page-and-link-checks) apply to these identical files. Rechecked the title pages and the two public paths.

| Reading copy | SHA-256 |
| --- | --- |
| [Main paper](../output/pdf/signed-rules.pdf) | `d4b9d974931198144274c247ff605063e89a665f02492508ae624c1851cc2c70` |
| [Two variables](../output/pdf/two-variables.pdf) | `a6a2b4172b2d2d4a8643f676dba24371154f3a66ea27d650382d93e45d66bcb3` |

The [proof review](direct-demand.md) records 824 exact axiom audits and fresh kernel replay of 119 modules on the unchanged formal sources. Publication changes only documentation. No theorem or experiment required another run.

## Independent reading

A separate reader checked the shortened README, paper guide and results against the original README and claims. The reader found no mathematical contradiction. We made both sort premises and directions explicit, limited the status to what we have verified, specified finite supporting tables and restored the scope of direct calls under binders and inside annotations. All 120 distinct file or web destinations from the old README remain available in the README or results guide.

The [local checks](../scripts/check.py) passed, including 35 tests. The generated index and links passed after the publication edits. See [issue 56](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/56) for remote evidence.
