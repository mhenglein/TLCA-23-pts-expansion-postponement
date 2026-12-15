# Separate the proposed equality from the existing loop arguments

15 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137) · [Source](notes/2026-12-15-equality-at-a-head-display.md)

Main reference [f06691b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f06691b5d62729577d035c0a941127c3d1af80c0) at `f06691b5d62729577d035c0a941127c3d1af80c0`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d487902d982ed8580037df509776a849b44699b9) with research through `0853b61dbcfb3724ab6f02c36d1d4e38f7a0fd43`.

The sketch excludes computing the C039 equality using only the existing C018 parameters. Even recovering a sorted display for the two-step reflexivity example would settle historical expansion postponement. Infrastructure passed. The focused Lean tests described in the note do not verify the full argument.

## Next test

Test whether changing admissible arguments forces the two-branch head display. Check when the result of the head variable must already reduce to a sort before application. Historical postponement remains open.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
