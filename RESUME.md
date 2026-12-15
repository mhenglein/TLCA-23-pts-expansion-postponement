# Test finite entry of a closed normal term

15 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137) · [Source](notes/2026-12-15-stages-of-the-argument-test.md)

Main reference [f06691b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f06691b5d62729577d035c0a941127c3d1af80c0) at `f06691b5d62729577d035c0a941127c3d1af80c0`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/22f054a5b5aec5d3f854bac9b500b56bea5a351e) with research through `64a6e82b4df6baa34568d275afd121d3a373c5a2`.

The draft places one closed normal term at stage ω+1 or earlier. In the stated systems admission at any finite stage would give historical expansion postponement, and postponement would give stage one. Infrastructure passed. The proof is informal and gives neither a finite bound nor a counterexample.

## Next test

Separate the uses of a declaration and test when the copies can be identified by substitution. Check whether they may need different permissions to contract. Keep the global finite-bound approach parked.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
