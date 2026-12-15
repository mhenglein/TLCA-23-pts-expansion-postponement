# Reflect typing through a single closing substitution

15 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137) · [Source](notes/2026-12-15-following-an-eta-expansion.md)

Main reference [f06691b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f06691b5d62729577d035c0a941127c3d1af80c0) at `f06691b5d62729577d035c0a941127c3d1af80c0`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/8ee66c4beaec2010e72094846c94862b4a044268) with research through `3f5d93aca282382acb91fd5b230d70c37601a492`.

The draft studies identities and two distinct obstacles to transferring a typing through eta expansion. In Ω⁺ or ★ it proposes a single closing substitution that preserves and reflects reduction-only typability and existence of a typable reduct for ordinary subjects in a valid reduction-only context. The general proofs are informal. Infrastructure passed.

## Next test

Test whether closed arguments retain precisely the required assignments after arbitrary reductions in dependent declarations. Historical expansion postponement remains open. Keep the printed direction separate.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
