# Test head steps when the function is computed

15 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137) · [Source](notes/2026-12-15-testing-a-computed-operator.md)

Main reference [f06691b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f06691b5d62729577d035c0a941127c3d1af80c0) at `f06691b5d62729577d035c0a941127c3d1af80c0`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/4e1115d8d6998234abc0dd0959707ce9d741a2a2) with research through `f4e5c8ba37795dedf180072f103db1886360f97b`.

The draft tests how to type a dependent return and its selector. For the fixed operator a successful closed argument would force a marked identity contraction on every reduction to a product. In the stated typed equality proof the first discrepancy needs a reverse step. These conditional exclusions do not settle historical postponement. Infrastructure passed. The general arguments are informal.

In the [new test](notes/2026-12-15-testing-a-computed-operator.md), a bad head step within h requires a failed comparison at some level at most h. Checking the two arguments alone can miss the domain of a computed product. Infrastructure passed. E001 remains unknown and there is no full formal check.

## Next test

Check the fields of a computed product without ruling out legitimate dependence on the actual argument.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
