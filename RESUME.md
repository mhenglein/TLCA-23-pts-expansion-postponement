# Reduce historical failure to one identity test

15 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137) · [Research note](notes/2026-12-15-identity-self-loop.md)

Main reference [db49c79](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/db49c797f14fe2dbbcd26aad2771f14a32b463f7) at `db49c797f14fe2dbbcd26aad2771f14a32b463f7`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/bbf8ae109f884333debb0a41aef9f1de8acbad21) with research tracked through `174fb2e6764faeba2bdbe6e780bcae69b3bb18f4`.

The sketch reduces historical failure to a self-loop at the closed polymorphic identity for tables with e:e and both (s,e,e) and (e,s,e) for every s. The existence of that loop is open. Finite successful tests need not persist. The printed rule is a separate question. The infrastructure checks passed.

[Test simultaneous reduction under a conversion restriction](notes/2026-12-15-reducing-exact-proofs.md) · The note gives a restricted historical postponement argument for every table under explicit constraints on conversion witnesses. The unrestricted case remains open.

## Next test

Check whether an interpreted product can retain its codomain computation without a restriction on the domain.

Check whether a shared reduction can respect all sort comparisons across an exact proof under dependent substitution.

Follow the Global Attack Board on main. Earlier formal work remains archived. Keep new formalization and typesetting on hold.
