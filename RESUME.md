# Separate typing each projection from executing its calls

15 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137) · [Source](notes/2026-12-15-domains-for-individual-uses.md)

Main reference [f06691b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f06691b5d62729577d035c0a941127c3d1af80c0) at `f06691b5d62729577d035c0a941127c3d1af80c0`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/74518f36a5ece8bdbb1097259118a4d7b4d3f5bb) with research through `27431a332593c706a96aed355eac823231c38751`.

Separate copies support finite computations. A modified representation types every projection with its applications active. Another marking supports execution through one call. The draft obstruction concerns a single terminating marking under unbounded demands. It does not refute historical expansion postponement. Infrastructure passed. The general proofs are informal.

## Next test

Test an acyclic sequence of definitions. When removing the first inserted identity, can all typings disappear? Allow the finite demand to vary with the observation. Keep the printed rule separate.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
