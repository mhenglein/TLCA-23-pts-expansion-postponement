# Test joint omission in a normalizing expression

15 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137) · [Source](notes/2026-12-15-recognizing-a-demand-for-a-sorted-assignment.md)

Main reference [db49c79](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/db49c797f14fe2dbbcd26aad2771f14a32b463f7) at `db49c797f14fe2dbbcd26aad2771f14a32b463f7`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f96ad25393c8831648d65ecc7c7ed09f25e8312a) with research through `560b2fcce0afc73c87c03eb74c1b68ff02a1278b`.

In the stated systems two separately sorted reducts may each omit a different variable. The informal proof reduces historical expansion postponement to finding a sorted reduct omitting both, even when the expression has a normal form. Infrastructure passed. The unrestricted question and Six remain open.

## Next test

Check whether a finite reduction graph of the subject suffices for joint omission and distinguish the reduction graphs of the assignments.

Use the Global Attack Board on main. Keep pre-reset work archived and new Lean and typesetting work on hold.
