# Research archive · TLCA 23

The [paper](../output/pdf/paired-return.pdf) and [Lean replay](../README.md#verify-the-counterexample) on main give the current result. Older snapshots can contain open questions that the counterexample has since answered.

## Research snapshots · 17 December 2026

Each tag preserves the exact tip and ancestry of a research branch. These snapshots include exploratory and unreviewed work. The [draft handoff](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/873d41fdc2e5b467bb5a1830fbd139b064e6eebb/RESUME.md) records the earlier state of the investigation.

| Contents | Archive tag | Original branch tip |
| --- | --- | --- |
| Aggregate draft and resumption notes | [archive/2026-12-17/draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/873d41fdc2e5b467bb5a1830fbd139b064e6eebb) | `codex/draft-tlca-23-20261214` · [873d41f](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/873d41fdc2e5b467bb5a1830fbd139b064e6eebb) |
| Earlier paper editions | [archive/2026-12-17/papers](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/f2d3b9b1c0394e08aa12eed16f76ed400a04412c) | `codex/papers-tlca-23-20261214` · [f2d3b9b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f2d3b9b1c0394e08aa12eed16f76ed400a04412c) |
| Search experiments and controls | [archive/2026-12-17/search](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/fdaad609b3b270b1cea2489b3a30945f6785e638) | `codex/route-a-closure` · [fdaad60](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/fdaad609b3b270b1cea2489b3a30945f6785e638) |
| Annotation safety | [archive/2026-12-17/below-domain](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/3ed01530fedaf9d3abdeeece88b3a15851a18d53) | `codex/tlca23-below-domain` · [3ed0153](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/3ed01530fedaf9d3abdeeece88b3a15851a18d53) |
| Domain list notes and review | [archive/2026-12-17/domain-lists](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/dfccc3b324ff0ae9c205f7d26d7b5bf455403566) | `codex/tlca23-domain-lists` · [dfccc3b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/dfccc3b324ff0ae9c205f7d26d7b5bf455403566) |
| Identity experiments | [archive/2026-12-17/identity](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/717cdc8f4ff8589a53d4cc5409518cf55ddc77f5) | `codex/tlca23-identity-r2` · [717cdc8](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/717cdc8f4ff8589a53d4cc5409518cf55ddc77f5) |
| Two-binder criterion | [archive/2026-12-17/joint-check](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/57a18676928e428f6aaeda3592270b50cbf5f095) | `codex/tlca23-joint-check` · [57a1867](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/57a18676928e428f6aaeda3592270b50cbf5f095) |
| Conditional return-site results | [archive/2026-12-17/return-site](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/d31fddd2aa61d0efb02e29b81bad9330354206e6) | `codex/tlca23-return-site` · [d31fddd](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d31fddd2aa61d0efb02e29b81bad9330354206e6) |

To inspect a snapshot, fetch the tags with `git fetch origin --tags` and use, for example, `git show archive/2026-12-17/draft:RESUME.md`.

## Integrated work

The following five tips are ancestors of, or identical to, [the reviewed main revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/7f47417fe8610a60afa7d3e9ba9dace71966884b). Their commits remain accessible on main.

* `codex/tlca-23-paired-prior-work` · [7f47417](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/7f47417fe8610a60afa7d3e9ba9dace71966884b)
* `codex/tlca23-audit-20261216` · [eb5deff](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/eb5deff89270b4c48606dad45e75f10b86d030fc)
* `codex/tlca23-hygiene-20261216` · [009cff6](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/009cff69e9f2e87b8eb0c3c27d27e0e3f5d910b6)
* `codex/tlca23-lean-20261216` · [52c8015](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/52c8015179ce7bef491a297d9f301fe9dca3b1e1)
* `codex/tlca23-proof-20261216` · [5fa87f1](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/5fa87f163de9bed812c0c54e2f8d2d361d7b8bba)

---

## Historical audit · 16 December 2026

The remaining sections record the original snapshot. Branch counts, ownership and recommendations refer to that date.

**Keep all nine heads in this snapshot.** Both pull requests reached `main`. None of the eight other tips did. Only `codex/tlca23-identity-r2` has its entire file change preserved on another head. It still carries the cited construction and 65 commits unique to that branch. Preserve that history before considering retirement. No tag, branch or archive needs removing for this handoff.

Use the [checked result and replay](../README.md#verify-the-counterexample) on [main at ae84370](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/ae84370e6325ee8a3839ac13d66cf969cb822cd1). The [original construction](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7756793530), [independent reconstruction](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7757366440) and [integration check](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/139#issuecomment-7757924371) are separate contributions. The latter two owners released their paths. [#128](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/128#issuecomment-7757924909) records the negative answer for the traditional rule. Earlier open-status text in drafts and papers predates it.

## Disposition by branch

Counts are commits **behind / ahead** of the pinned main, including merges. File counts cover each branch’s changes since its merge base. All branch names below are relative to `refs/heads/`. A release covers the named paths only.

| Branch | Merge base | Behind / ahead | Evidence and disposition |
| --- | --- | ---: | --- |
| `main` | `ae84370` | 0 / 0 | **Retain as baseline.** [Proof note](../notes/2026-12-16-independent-test-of-the-paired-return.md) and [driver](../experiments/paired-return-independent/replay.py). |
| `codex/draft-tlca-23-20261214` | `2b25a52` | 4 / 46 | **Keep archive.** Of 220 paths, 207 are absent on main, nine differ and four match. Includes pre-reset library work and unreviewed inductions. [Archive handoff](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7760154123) and [RESUME](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/873d41fdc2e5b467bb5a1830fbd139b064e6eebb/RESUME.md) rule out wholesale integration. |
| `codex/papers-tlca-23-20261214` | `2b25a52` | 4 / 1 | **Keep frozen.** Of 56 changed paths, 54 differ from their counterparts on main. The two additions are `paper/current-results.tex` and `output/pdf/current-results.pdf`. [#122 release and hold](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122#issuecomment-7716536556) applies to an earlier guide. |
| `codex/route-a-closure` | `f06691b` | 2 / 65 | **Keep search evidence.** 47 experiment files and 41 notes absent on main. [#136 claim](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136#issuecomment-7716655819), [handoff](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136#issuecomment-7753062252) and [final note release](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136#issuecomment-7753183009). The controls retain value even though the search question has an answer. |
| `codex/tlca23-below-domain` | `c46f8a7` | 15 / 3 | **Keep for review.** All ten additions are unique, covering annotation safety, a review and eight supplement files. [#124 release](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124#issuecomment-7715625152). |
| `codex/tlca23-domain-lists` | `dfe1d76` | 54 / 1 | **Keep the two additions.** [#124 release](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124#issuecomment-7714878826) separates the integrated supplement from `notes/2026-12-14-domain-lists.md` and `reviews/domain-lists.md`, both absent on main. |
| `codex/tlca23-identity-r2` | `db49c79` | 3 / 65 | **Keep for provenance.** All 57 additions match the draft, none are on main. [#137 claim](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7721732482) and [release](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7759387391). See the history check below. |
| `codex/tlca23-joint-check` | `c46f8a7` | 15 / 2 | **Keep for review.** Nine unique additions for the two-binder criterion, including seven supplement files. [#124 release](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124#issuecomment-7715248779) retained the separate below-domain scope until its later release. |
| `codex/tlca23-return-site` | `4edf5f3` | 10 / 8 | **Keep conditional results.** Two notes, two reviews and 30 supplement files absent on main. [#130 handoff](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/130#issuecomment-7716458202) and [#129 release](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/129#issuecomment-7716467251) cover the tip. The later Trace work was [parked locally and released](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136#issuecomment-7716655819). |

## What matches exactly

- **Identity history.** At `717cdc8` and `873d41f`, `experiments/overnight-identity-r2/` has tree `597dac0dce7f2a954ec79d2a5b007da201d47797` and `notes/overnight-identity-r2.md` has blob `a79ffaec9ff1f25e3393f1b13399190bab488d11`. The aggregate addition against each merge base on those paths has stable patch ID `fa6142abb41c7194b108858321f2844ec3468e54`. Only the identity head reaches [d41ae9e, §§113–115](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/d41ae9ee386f8871cbbf879b5440ee9317ca9a0a/notes/overnight-identity-r2.md#113-a-candidate-counterexample-in-the-one-sort-system), cited in the [proof](../notes/2026-12-16-independent-test-of-the-paired-return.md#provenance-and-scope) and [exclusion](../experiments/paired-return-independent/negative.md). This is the sole **conditional** retirement candidate. First ensure a durable ref preserves all 65 commits, recheck citations and obtain owner clearance.
- **Paired return.** [8c8ac62](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/8c8ac62db89e17ae165e1335ef93595af08b90aa) and [d1f6386](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d1f63868b80ec6bbe264bbd9b75d2c0b3954fde8) have the same five files and stable patch ID `00bdfeef5db3c9077807df3308ab8d6948303c9c`. The [earlier archive](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/da50263e9cf7950546735a45e64e96bed1c98ac8/RESUME.md) preserves the handoff. Draft and main share the four-file `experiments/paired-return-independent/` tree `37fc3bbebb5198c076ab10e71dd8295176c86ee2`. Main updated the note’s integration and review status at `ae84370`.
- **Domain lists.** [c02bb2e](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/c02bb2e6808321ff92202f35cea656e4a5f7bb28) merged `dfe1d76`. The supplement tree `cf37c8c93d116d71adaeb4a8050dcb1741916580` is identical on the branch and main. The later documentation commit `dfccc3b` is outside that merge.

## Pull requests and ownership

The only two advertised `refs/pull/*/head` refs match GitHub’s two merged PRs. Neither source branch remains under `refs/heads/`. Each PR head is the second parent of its merge on main. Every path changed from the PR merge base still matches the head at `ae84370`.

| Pull request and release | Head SHA | Merge SHA | Matching paths |
| --- | --- | --- | ---: |
| [#125](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/pull/125) · `codex/compatible-screening-20261214` · [#123](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/123#issuecomment-7701712544) | `c8958a8a4058cff83db3962e2e218c43855a508e` | `fdbe9c2b93e328f01f819db24cb8c1fcd7d70568` | 20/20 |
| [#127](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/pull/127) · `codex/sort-recovery-20261214` · [#126](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/126#issuecomment-7703998047) | `e379a3cee10f19412539634ae72a6f976f15259c` | `60653176d372e8b815ae623e50d12aff010e7cc4` | 7/7 |

The open issue list at the snapshot also included [#138](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/138) for independent strategy review. The four new claims below started from `ae84370` and had no advertised head yet. Keep these scopes separate and check the latest issue comments before reuse.

| Claim | Assigned branch | Scope at claim |
| --- | --- | --- |
| [#140](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/140#issuecomment-7765635469) | `codex/tlca23-audit-20261216` | Baseline review in `reviews/paired-return-audit.md` |
| [#141](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/141#issuecomment-7765636489) | `codex/tlca23-proof-20261216` | Short proof note and optional `experiments/paired-return-short/` |
| [#142](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/142#issuecomment-7765635526) | `codex/tlca23-lean-20261216` | Certificate experiments and simplification review |
| [#143](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/143#issuecomment-7765643217) | `codex/tlca23-hygiene-20261216` | README, results guide and this audit. No generated clutter justified changing `.gitignore`. |

## Recheck the snapshot

At 09:30 UTC on 16 December 2026, `git ls-remote --heads --tags origin` returned these heads and no tags. The main tree was `50708ec99718a597b1e4d51344ecf20de103566b`. The 26 PDFs in [Working papers](research-guide.md#working-papers) have corresponding sources and links. They are retained editions. No tracked Python cache, Lean build output or typesetting intermediates were found on main.

```text
873d41fdc2e5b467bb5a1830fbd139b064e6eebb refs/heads/codex/draft-tlca-23-20261214
f2d3b9b1c0394e08aa12eed16f76ed400a04412c refs/heads/codex/papers-tlca-23-20261214
fdaad609b3b270b1cea2489b3a30945f6785e638 refs/heads/codex/route-a-closure
3ed01530fedaf9d3abdeeece88b3a15851a18d53 refs/heads/codex/tlca23-below-domain
dfccc3b324ff0ae9c205f7d26d7b5bf455403566 refs/heads/codex/tlca23-domain-lists
717cdc8f4ff8589a53d4cc5409518cf55ddc77f5 refs/heads/codex/tlca23-identity-r2
57a18676928e428f6aaeda3592270b50cbf5f095 refs/heads/codex/tlca23-joint-check
d31fddd2aa61d0efb02e29b81bad9330354206e6 refs/heads/codex/tlca23-return-site
ae84370e6325ee8a3839ac13d66cf969cb822cd1 refs/heads/main
```

With those objects available, substitute any recorded tip for `tip`. Check live refs for drift first. The last comparison should be empty for the two pinned identity paths.

```sh
git ls-remote origin 'refs/heads/*' 'refs/tags/*' 'refs/pull/*/head'
main=ae84370e6325ee8a3839ac13d66cf969cb822cd1
tip=717cdc8f4ff8589a53d4cc5409518cf55ddc77f5
draft=873d41fdc2e5b467bb5a1830fbd139b064e6eebb
git merge-base "$main" "$tip"
git rev-list --left-right --count "$main...$tip"
git cherry "$main" "$tip"
git diff --name-status "$main...$tip"
git diff --exit-code "$tip" "$draft" -- notes/overnight-identity-r2.md experiments/overnight-identity-r2/
```

Across the eight side branches, `git cherry` found no patch already on main. Comparing `git log --no-merges -p --format=%H "$main..$tip" | git patch-id --stable` across branches gave 178 distinct non-merge patches. A copied directory can span many commits. For each path from the three-dot diff, compare its mode and object ID in `git ls-tree -r` at both tips. This detects exact copies even when individual patches differ. Count commits reachable only from a given tip with `git rev-list --count "$tip" --not` followed by all other pinned head SHAs.
