# Compare returns before the last projection

15 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137) · [Source](notes/2026-12-15-before-the-last-projection.md)

Main reference [f06691b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f06691b5d62729577d035c0a941127c3d1af80c0) at `f06691b5d62729577d035c0a941127c3d1af80c0`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/0fbda898341cee5a32cf4c463f3b0bd55db6209d) with research through `bfcdf074ef7f49d1069954017b6be829fb7dd258`.

The [recovery argument](notes/2026-12-15-recovery-under-further-contractions.md) reduces the question to a last projection. For a restricted comparison of product domains a failure requires an odd cycle. The general case of dependent returns remains open. Infrastructure passed. Lean 4.33.1 independently checked the abstract graph lemma DomainOrbit.colour via stdin. The projection and recovery arguments remain informal.

## Next test

Test a second dependent domain while keeping a unique next argument. Match its actual value to the declaration at which recovery is needed.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
