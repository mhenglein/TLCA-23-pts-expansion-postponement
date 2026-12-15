# Test an infinite sequence of sorting requests against an exact typing

15 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137) · [Source](notes/2026-12-15-sorting-the-principal-assignment.md)

Main reference [f06691b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f06691b5d62729577d035c0a941127c3d1af80c0) at `f06691b5d62729577d035c0a941127c3d1af80c0`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/767050c16fdcf842246b55d9eedc9023e64a149d) with research through `e3c79ffae4c33554de8bca237af1011d484198ff`.

The draft extends the closing substitution to dependent application trees. It gives a closed normal judgment in ★ with an exact reduction-only derivation where recursively sorting unreduced principal assignments can continue forever. This is an obstruction to the proposed strategy. Infrastructure passed. The general proofs are informal.

## Next test

Check whether a dependent call can retain a later request literally at each stage with the two-stage dependencies intact. Historical postponement remains open and the printed rule is separate.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
