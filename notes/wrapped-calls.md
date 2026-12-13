# Identity arguments in a head computation

13 December 2026 · TLCA-23-wrapped-calls · [Issue 61](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/61) · main `15baea952ea6c1efef2e6e1e8d1f87d97af02a3f`

## Question and route

Use [Q038](../research/questions/Q038.md) literally. Start at one finite ordinarily typed term in an arbitrary context of any PTS. A move follows weak-head steps to a product. Select a lambda anywhere in the product with a direct or identity-wrapped call of its own variable. Continue at X in its own scope, without reducing in the product. First require the identity annotation Y to be the weakening of X. Then allow any Y. Under ordinary typing Y must be convertible to the weakening, even if it mentions h. No uniqueness of sorts is assumed.

1. Trace the new case in [C040](../research/claims/C040.md). Substitution can put an identity for u in (u h) a. Use inversion on both sides of the supplying call. Check neutral X against the deliberately untyped substitution and check a genuine positive instance.
2. For equal annotations, follow the product of Y at a twice-applied identity. Account for the shift back to X. Try recording both these products and the products at direct calls. An identity supplied by a contracted head redex needs its own product record if its annotation can expose a product. Try well-founded induction on these subsidiary head computations. Check whether this extra induction follows from typing.
3. For arbitrary Y, recover X from the actual occurrence of h. Check precisely when an identity supply can first require an extra record. Keep the choice of X distinct from any alternative choice of Y. Separate a condition on paths from the actual move.
4. Try to break each sufficient condition with an indexed loop. Check finite chains of arbitrary depth and the implications for [Q036](../research/questions/Q036.md), [Q018](../research/questions/Q018.md) and [historical EP](../research/problem.md). Preserve the direction of reduction and the exact context, subject and type.
