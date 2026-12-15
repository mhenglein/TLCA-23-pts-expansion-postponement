# Test dependent applications while the argument keeps reducing

15 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137) · [Source](notes/2026-12-15-reducing-the-argument-of-a-marked-call.md)

Main reference [f06691b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f06691b5d62729577d035c0a941127c3d1af80c0) at `f06691b5d62729577d035c0a941127c3d1af80c0`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/43dd39b28485d49d5af0a75814eefffe9046f2e9) with research through `81f5a5ad3c6152ea7af9132437fa4b866a3a5119`.

For a dependent application, the argument need not normalize if each request admits an answer satisfying one of the stated comparison criteria. The draft also identifies a class of C092 inputs on which the comparison fails. This does not refute historical expansion postponement. Infrastructure passed. The focused Lean tests are separate from the general informal argument. E001 remains unknown.

## Next test

Trace how the assigned type of an identity changes when a binder is consumed. Determine which part of the remaining assignment must be sorted again after supplying the actual argument.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
