# Follow a repeated abstraction into an actual missed return

16 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137) · [Source](notes/2026-12-16-which-operator-receives-the-copy.md)

Main reference [f06691b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f06691b5d62729577d035c0a941127c3d1af80c0) at `f06691b5d62729577d035c0a941127c3d1af80c0`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/8a137f7a0022e83aa15ba82688a8eb797631d2d6) with research through `cc51f28d728c75d4ee0f6c869f5862588401ca19`.

The [first argument](notes/2026-12-16-tracking-the-repeated-abstraction.md) traces a recurring abstraction through missed requests. The second works within the original specification. A hypothetical failure forces repeated use of a copy as an operator and a repeated pair of binders leading to missed requests. A typed loop has similar uses and succeeds. These are informal arguments. The two focused Lean 4.33.1 stdin checks for finite paths and the control loop passed, as did infrastructure. Historical EP remains open.

## Next test

Compare the type actually returned for the body with the recorded assignment. Can every possible sorted reduct fail even when the repeated argument can be erased?

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
