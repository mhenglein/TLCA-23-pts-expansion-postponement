# Reduce historical failure to one identity test

15 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137) · [Research note](notes/2026-12-15-identity-self-loop.md)

Main reference [db49c79](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/db49c797f14fe2dbbcd26aad2771f14a32b463f7) at `db49c797f14fe2dbbcd26aad2771f14a32b463f7`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/bbf8ae109f884333debb0a41aef9f1de8acbad21) with research tracked through `ce03560543928d8e40f5b4f3c585721562c720bd`.

The sketch reduces historical failure to a self-loop at the closed polymorphic identity for tables with e:e and both (s,e,e) and (e,s,e) for every s. The existence of that loop is open. Finite successful tests need not persist. The printed rule is a separate question. The infrastructure checks passed.

## Next test

Check whether a shared reduction can respect all sort comparisons across an exact proof under dependent substitution.

Follow the Global Attack Board on main. Earlier formal work remains archived. Keep new formalization and typesetting on hold.
