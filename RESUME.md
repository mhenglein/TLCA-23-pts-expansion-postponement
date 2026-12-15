# Test open returns and the fifth head step

15 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137) · [Source](notes/2026-12-15-sorting-a-return-before-its-arguments.md)

Main reference [f06691b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f06691b5d62729577d035c0a941127c3d1af80c0) at `f06691b5d62729577d035c0a941127c3d1af80c0`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/398e6f1ed6f372fed85650e0b40aa154d1628099) with research through `7149072dad9edfbe613e628cda23e76117ce354a`.

The [head evaluation test](notes/2026-12-15-which-head-steps-need-an-open-domain.md) distinguishes four safe weak-head steps from a fifth that can encode the full problem. For the stated normal input applied to the polymorphic identity, two compatible contractions retain sorting. The third may already encode the full problem. Lean 4.33.1 checked four, force and supply via stdin. The equivalences are ordinary arguments. Infrastructure passed. Historical EP is open.

## Next test

Can a sorting of the open return survive the identity contraction inside the declaration of y? Test descent on the original sorting proof before instantiating the remaining arguments.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
