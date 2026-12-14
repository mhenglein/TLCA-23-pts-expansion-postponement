# Returning to the same declaration

14 December 2026 · [Issue 130](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/130) · [Review](../reviews/return-site.md) · [Identity proof](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/a67ca5c09f32ca2db07ba9f92010fe2cd89b7d47) · [Three-variable proof](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/781988493acb026a39f590cede35e1dda63a4b66)

Consider the identity applied to z in X:e, z:X. The only step is

    (λx:X.x) z  →  z .

Both sides have type X using reduction-only typing, written R. The following construction puts this step into the comparison in [C113](../research/claims/C113.md). If historical expansion postponement fails, a step of its infinite chain can start and end at exactly the same source. This conclusion is **conditional**. It gives no actual failure.

## Which comparison?

An R assignment V of a answers A when [C112 Fits](../research/claims/C112.md) holds from A to V. It requires conversion and the ability to respond to every well-founded challenge using ordinary substitution, reduction of A, sort requests and applications. A source records the surrounding context plus the annotation, body and actual of a redex. A [C113 edge](../formal/FrontierResearch/DomainDescentEdge.lean) chooses a common ordinary substitution and independent reductions on these three parts. Its new annotation A has an R sort. The actual a has an R assignment V below A but has no answer to A. Along the reduction A ↠ V one marked contraction turns a non-answer into an answer. The new source records that redex with its surrounding context. The edge also requires an actual failed comparison and failure at an instance of the new source.

## Fixed identity source

Write

    D(X,m) = Πk:((e → X) → e). k (λd:e.m)
    G(X,m) = D(X,m) → e
    A      = G(X,(λx:X.x) z)
    V      = G(X,z)
    a      = λt:D(X,z).e .

All three written typings A:e, V:e and a:V hold in R whenever e:e and the two mixed product rules (s,e,e) and (e,s,e) hold for every s. A contracts to V in one step. This step is the only redex in A. V is normal. The source H includes X,z,k,d in declaration order, with the identity redex under k,d. No choice of fresh names is needed in the [de Bruijn formulation](../supplements/return-site/ReturnIdentity.lean).

The ordinary map back to X,z sends X to A, z to a, k to the constant e function on e → A and d to e. Ordinary conversion checks a:A. It specializes H to (λx:A.x) a. This has R type A by reducing just the input of its assigned product to V. Its contractum a still has R type V.

Any R assignment of a convertible to A reduces from V. Invert the lambda. Its sort body e can have several axiom targets, but the product codomain must be convertible to e, so the target is e. Thus Fits from A to such an assignment would imply Fits from A to V by expansion on the right. Given Block(A,V) this proves the non-answer. On the other side a answers V directly. The [map and return proof](../supplements/return-site/ReturnMap.lean) supplies both Failure(H) and Edge(H,H). [ReturnOnly](../supplements/return-site/ReturnOnly.lean) fixes the next source for every Switch on these inputs. It does not assert uniqueness of all witnesses, or of the possible substitutions at H.

## Where Block comes from

Suppose Γ ⊢R (λx:L.b) u:T and **no reduct** of b[u/x] admits any R assignment. [C114](../research/claims/C114.md) supplies such a call on failure in Ω⁺ or ★. The following argument uses only the empty prefix of the later arguments.

1. Inversion gives b:B under x:L and an R-sorted Πx:L.B, with u assigned a reduct of L. Put F = Πh:(B → e). h b under x:L. This has R sort e. [The fixed argument position](../supplements/return-site/ReturnPack.lean) forces every typing of a reduct of F[u/x] to give a typing of a reduct of b[u/x], after dropping h.
2. Add g:Πx:L.F to Γ. With the necessary weakenings let M = (λx:L.F) u, U = F[u/x] and w = g u. Then M:e in R, M ↠ U and w:U in R. No reduct of U can have any R assignment. More strongly, no reduct of w can have an R-sorted R assignment. Invert application at g, reduce the codomain and specialize it at the reduced argument. Every possible type is below U. [ReturnLift](../supplements/return-site/ReturnLift.lean)
3. Use M and w for X and z in an ordinary substitution. The left side has R sort e since (λx:M.x) w has type M by reducing only the domain to U. No reduct of the right side can have that sort. Otherwise extract a reduct of λd:e.w through the variable k. Its introduction would require a sorted assignment of a reduct of w. [ReturnIdentity](../supplements/return-site/ReturnIdentity.lean) formalizes the resulting challenge using one move and one test.

In [ReturnBridge](../supplements/return-site/ReturnBridge.lean), failure of universal EP is equivalent to Edge(H,H) in Ω⁺. In ★ the result is equivalent to failure in ★ itself. In each converse the edge supplies a C113 Failure, which excludes EP. The statement does not assume that ★ alone tests every specification.

## Three variables and an ordinary endomorphism

A second source has just X:e, z:X, K:X → e and the term J = (λx:X.K x) z. Its declaration step from J → e to K z → e uses the root redex of J. Substitute J → e for X, the constant e function on K z for z and the constant e function on J → e for K. This is a map from the context to itself. [ReturnEdge](../supplements/return-site/ReturnEdge.lean)

For the challenge take X = M, z = w and K = λx:U.D(M,x) using the data above. In ordinary typing K has type M → e by conversion. In J, contract the application of K inside the outer binder first. This recovers an R-sorted term since x is still declared at M. In K w every reduct retaining the head redex would have to sort a reduct of U. Every reduct contracting it would recover D(M,w), which the argument in step 3 rules out. [ReturnDemand](../supplements/return-site/ReturnDemand.lean) checks both possibilities, including prior reductions inside the components. [ReturnRoot](../supplements/return-site/ReturnRoot.lean) proves both equivalences for this source too.

The loop refutes the strategy of assigning a strict decrease to every C113 edge in a hypothetical failure. A proof could still select different instances or keep extra information from the initial genuine loss. [Issue 129](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/129) tests the effect of fixing the original ambient context.
