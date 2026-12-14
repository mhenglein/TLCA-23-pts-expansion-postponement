# Where the identity test can lose all typings

14 December 2026 · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f0c2afb2f5016cad74d96ac40ec422281f6acadf) · [Checks and review](../reviews/identity-probe.md)

Write H = ΠX:e.X → X, I = λX:e.λx:X.x and K = H → e. Take the term

    k = λi:H.i (T → e) F d        with F = λx:T.b and d = λX.c.

Its application to the identity takes four outer steps.

    k I  →  I (T → e) F d  →  (λu:T → e.u) F d  →  F d  →  b[d/x]

Suppose [historical EP](../research/problem.md) fails in a system with e:e and rules (s,e,e) and (e,s,e) for every s. Then we can choose the context and inputs so all five terms have **exactly the requested R typing at e**, yet some later reduct has **no R typing at any assignment anywhere below it**. Even after reducing k as far as desired, the identity test still fails and the same construction can be recovered further down. The single occurrence of i survives every reduction of k. These conditions together also suffice for failure.

The new conclusions concern independent reductions, exact restoration and the endpoints that are lost. [C109](../research/claims/C109.md) already supplies the two lambdas and the loss below their contractum. The implication to the [C033](../research/claims/C033.md) self-edge uses the first seven modules of [identity-edge](2026-12-14-identity-edge.md). The converse from failure here starts directly from C109. It does not require the promotion or fundamental theorem of that earlier supplement.

## Assumptions and exact statements

Use the upper and lower classes of the [alternating construction](../formal/FrontierResearch/Alternating.lean). Upper members must meet tests against lists of lower members, after every allowed renaming. A test on an application at assignment A asks, for every reduct, for a further R-typed reduct at some reduct of A. The empty list still asks for this property. Write Recover(m) for existence of any R typing at any reduct of m, in the same context. A failed test at e alone need not entail failure of Recover.

[Input](../supplements/identity-probe/ProbeData.lean) includes all of the following.

* T has an R sort. After each allowed renaming and each reduction of the renamed T, there is a further reduct with some R sort. The sort can change.
* F and d have R typings and are upper at T → e and T respectively. F uses the literal annotation T and b has R sort e under x:T. Both F and d are lambdas.
* Some reduct of F d fails Recover.

C109's [Direct](../formal/FrontierResearch/UpperCallFinal.lean) gives these hypotheses. Its safety assumption at a fixed sort implies the stated property of T by the empty list. Conversely the three arguments T → e, F and d make k upper at K by [bridgeUpper](../supplements/identity-edge/EdgeBridge.lean). The typing of F and d also yields k : K in R. A loss below F d is reachable from k I, making k a failed upper input. The [self-edge](../supplements/identity-edge/EdgeCycle.lean) at (Γ,I,H) then rules out EP.

## Independent reductions

Let T ↠ X, F ↠ g, d ↠ h independently. A reduction of F has form λy:A.c with T ↠ A. The current X and A need not agree. Using X as the new annotation without a proof would leave the argument and body typing unjustified.

[Alignment](../supplements/identity-probe/ProbeAlign.lean) joins X and A at M, so F reaches λy:M.c. The empty-list response for d gives h ↠ a with a : W in R and T ↠ W. Apply [matchBinder](../formal/FrontierResearch/Functions.lean) to the upper response for F at that lambda and the typing of a. It gives a domain Y below M, a further body c′ and the exact common typings

    Γ ⊢R Y : s′      Γ,y:Y ⊢R c′ : e      Γ ⊢R a : Y.

The fixed result sort e cannot reduce. Product formation therefore gives the exact introduction λy:Y.c′ : Y → e. Subject reduction and change of assignment preserve both upper memberships. The property of T passes to Y by composing reductions. The pair still has a lost request, since confluence joins its new application with the old lost request. The join itself fails Recover. There is no requirement that the old request remain reachable unchanged.

[The four stages](../supplements/identity-probe/ProbeSteps.lean) allow any independent reducts X, g and h at the three displayed positions. The aligned inputs can be reached inside any such stage. Each resulting stage has R sort e by a direct derivation. Thus each early term can **regain** R sort e. The proof makes no claim of R subject reduction.

## Endpoints and persistence

[Peel the applications](../supplements/identity-probe/ProbePeel.lean) in the outer steps. The head identity and its type are normal. A reduction either leaves a displayed application in place or reaches a reduct of its contractum. [Split the inner call](../supplements/identity-probe/ProbeLoss.lean) once more. Reductions of b and d before contraction can also be taken after substitution by compatibility. Hence for every m with no further R sorting at e,

    k I ↠ m    iff    b[d/x] ↠ m.

The forward direction uses recovery of the early stages. The reverse follows by taking the four steps. This statement compares reachable endpoints. It does not fix a contraction order for paths to them. R substitution types b[d/x] itself at e, so an actual loss must come later.

The body of k has a stuck variable head. [Every reduct](../supplements/identity-probe/ProbeShape.lean) is still a lambda of the displayed form, with reductions confined to its three shifted arguments. The arguments do not refer to i. Thus exactly one use remains, including occurrences in type annotations. Upper membership persists by reduction. If a later k′ passed the test at I, confluence would give the earlier test too. Alignment now restores all the original input conditions further below k′.

[Zero uses](../supplements/identity-probe/ProbePositive.lean) cannot suffice for any upper λi:H.b at K. After substituting I the body is just a renaming dropping the unused variable. Pull a reduction back along that renaming. The empty-list response under the lambda gives a further body with R sort e, since K and H are normal. The variable remains absent under reduction. Substituting the typed identity gives the required response in Γ.

## Scope and next question

[ProbeFinal](../supplements/identity-probe/ProbeFinal.lean) proves the equivalence in every system with the stated rules, in ★ separately and in Ω⁺ for the universal problem. The context is existential and R-valid. These are conditional witnesses. No actual failure, non-normalization requirement or general EP proof follows. The next question is whether closing the context into a product can preserve the upper tests. Arbitrary reductions of its declarations would have to admit a coherent R-valid context again.
