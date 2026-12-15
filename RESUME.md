# Locate a necessary reverse step in typed equality for the fixed operator

15 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137) · [Source](notes/2026-12-15-typing-a-contraction-before-using-it.md)

Main reference [f06691b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f06691b5d62729577d035c0a941127c3d1af80c0) at `f06691b5d62729577d035c0a941127c3d1af80c0`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/2cf10430a807c7751c88a2ed9644a2a6300bf4f8) with research through `3b6cad7113f2022e194fe1aa8505d0e047231151`.

The draft tests how to type a dependent return and its selector. For the fixed operator a successful closed argument would force a marked identity contraction on every reduction to a product. In the stated typed equality proof the first discrepancy needs a reverse step. These conditional exclusions do not settle historical postponement. Infrastructure passed. The general arguments are informal.

## Next test

Test a computed operator with a bound on head contractions. Check whether conversion requires looking beyond that bound when the return depends on the supplied argument.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
