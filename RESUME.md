# Bound observations after the first product in a dependent computation

15 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137) · [Source](notes/2026-12-15-before-the-next-identity.md)

Main reference [f06691b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f06691b5d62729577d035c0a941127c3d1af80c0) at `f06691b5d62729577d035c0a941127c3d1af80c0`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d55da21d0bf6417f9b398c0a01d5c904ac0e4fb3) with research through `cb76a0dc85fddf3bf8dade7a600156097add52f6`.

A draft constructs infinite dependent calls in ★. For the two-branch test with typed substitutions and the stated application interfaces, later observations cannot reach deeper calls than those used to expose the first product. The field bound includes transitive dependencies. Infrastructure passed. The general proofs are informal.

## Next test

Test whether a literal field can persist through dependent conversions at a finite cut, and which typing hypotheses remain necessary. Historical postponement is open. Keep the printed rule separate.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
