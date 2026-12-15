# Track repeated and dependent arguments through recovery

15 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137) · [Source](notes/2026-12-15-when-the-next-domain-uses-the-argument.md)

Main reference [f06691b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f06691b5d62729577d035c0a941127c3d1af80c0) at `f06691b5d62729577d035c0a941127c3d1af80c0`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/ec1893645efa84c045ee4ae6f90e9c5f9d14ffa6) with research through `2dbf30505e2e5f6d5ea359ad6b2c8f15932b19ee`.

The [first note](notes/2026-12-15-testing-the-next-domain.md) handles repeated dependencies with a restriction on leading lambdas. A second leading lambda can encode the whole problem. The second note gives two criteria for dependent arguments and a restricted substitution test. Historical expansion postponement remains open. I checked all three embedded Lean inputs on stdin with Lean 4.33.1 against the source checkout. They cover rowStep, allSystems, star and deletionExact. The wider transport arguments are informal. Infrastructure passed.

## Next test

Trace both head tests through the actual uses of a variable in an annotation. Can failure be exposed before an unrestricted substitution becomes necessary?

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
