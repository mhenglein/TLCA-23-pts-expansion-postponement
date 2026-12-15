# Trace recurrent arguments in a failed typing

15 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137) · [Source](notes/2026-12-15-recurrent-arguments-in-a-failed-typing.md)

Main reference [f06691b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f06691b5d62729577d035c0a941127c3d1af80c0) at `f06691b5d62729577d035c0a941127c3d1af80c0`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/a6b731aa3c03a14516fc1d8c035f187d0921e4e0) with research through `445bad02c42f48889d48d9f3e1239af1c10bb9d7`.

The draft argues that a failure forces infinitely many distinct supplied arguments, each consumed infinitely often. It also traces a bounded call, but the two traces may identify different arguments. The [paired-binder correction](notes/2026-12-14-head-test-limit.md) uses C092 where C089 alone was insufficient. Infrastructure and the focused Lean omission check passed. The general arguments are informal and historical postponement remains open.

## Next test

Test whether the failed installation must use an argument consumed again, or whether recovery follows when it depends on finitely many old values.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
