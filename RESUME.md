# Prove historical postponement under a restriction on assignment comparisons

15 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137) · [Source](notes/2026-12-15-lambdas-in-assignment-comparisons.md)

Main reference [f06691b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f06691b5d62729577d035c0a941127c3d1af80c0) at `f06691b5d62729577d035c0a941127c3d1af80c0`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/8f7d2f8b1f864a390c79fd5e31f27cb6b5bd666d) with research through `71c0f87c30fb6aa1571917ac971f506a9bbf6538`.

The draft proves the historical conclusion in every pure type system for derivations in which all assignment comparisons respect the stated restrictions on substitution into protected lambda bodies. It includes intervening declaration dependencies and allows bodies returning products or sorts. The proof is informal. Infrastructure passed. The unrestricted problem remains open.

## Next test

Test whether retaining the sorting of the chosen body assignment permits the parameter to affect the body. Check repeated uses requiring different levels of the same argument.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
