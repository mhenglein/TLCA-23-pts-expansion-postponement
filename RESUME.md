# Track a surviving copy of an abstraction in a minimal failure

16 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137) · [Source](notes/2026-12-16-separate-sorts-for-the-auxiliary-calls.md)

Main reference [f06691b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f06691b5d62729577d035c0a941127c3d1af80c0) at `f06691b5d62729577d035c0a941127c3d1af80c0`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/5a9a5234dfffdccb00d4d3995b35b240a0566b75) with research through `c736fcb290686f21574f6f9c8d7a72d6133397a1`.

The [changed binder](notes/2026-12-16-the-open-return-under-a-changed-binder.md) and [reuse tests](notes/2026-12-16-reusing-a-reduct-of-a-recorded-assignment.md) lead to a restriction on indexed minimal failures. A retained operand must contain an unapplied copy of the same genuine abstraction. The implication is an ordinary argument. Positive controls show that repetition alone is insufficient. Infrastructure, three focused Lean 4.33.1 stdin checks and both raw Python controls passed. Historical EP remains open.

## Next test

Follow the residual copy of the abstraction. Can its actual use force a new demand for the open return beyond another occurrence?

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
