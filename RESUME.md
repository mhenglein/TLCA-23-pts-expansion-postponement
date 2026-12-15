# Track repeated and dependent arguments through recovery

15 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137) · [Source](notes/2026-12-15-when-the-next-domain-uses-the-argument.md)

Main reference [f06691b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f06691b5d62729577d035c0a941127c3d1af80c0) at `f06691b5d62729577d035c0a941127c3d1af80c0`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/ec1893645efa84c045ee4ae6f90e9c5f9d14ffa6) with research through `2e6696a0d9a8479a383e36d73f016c4abd762467`.

The [first note](notes/2026-12-15-testing-the-next-domain.md) handles repeated dependencies with a restriction on leading lambdas. A second leading lambda can encode the whole problem. The second note gives two criteria for dependent arguments and a restricted substitution test. Historical expansion postponement remains open. I checked all three embedded Lean inputs on stdin with Lean 4.33.1 against the source checkout. They cover rowStep, allSystems, star and deletionExact. The wider transport arguments are informal. Infrastructure passed.

[One asymmetric comparison](notes/2026-12-15-which-comparisons-can-force-a-head-display.md) can express the full postponement question even in an otherwise normal annotation. The ordinary extension permits open normal predicates under the stated context assumptions. I also replayed the four trial and equivalence checks via Lean 4.33.1 stdin. The historical question and the existence of the two-branch display remain open.

## Next test

At the first product of the head test, can the actual derivation for the first normal function give a sorting below the required type without comparison to an independently chosen function?

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
