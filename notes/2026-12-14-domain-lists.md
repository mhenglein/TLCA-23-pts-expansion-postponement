# A second typing can first fail at a written double application

14 December 2026 · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Products](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f20d11860c4739ed9d1aec3eee57693f0464d17b) · [Written subterms](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/dc1259723c69970c6aa697d56fc913897bf8bf9a) · [Example](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/dfe1d7609a45061c4f30cb86b7a5fc6993691426) · [Verification](../reviews/domain-lists.md)

Consider the type system with axioms 0:0 and 1:1 and rules 000, 001, 011. Here ijk means that a domain at i and a codomain at j give a product at k. In the empty context the term

    (λx:0.λy:0.Πz:0.0) 0 0

has both sorts by R. First give the product 0 or 1 by the first two rules. Then use 000 or 011 twice to introduce the lambdas. The two calls preserve the selected result. Despite this ambiguity, in this system **any** subject with one R typing can meet any ordinary assignment up to a reduction of the requested type. The key fact is that all rules require domain sort 0.

Use [the historical problem](../research/problem.md). R permits assignment reduction and D permits ordinary conversion. A **gap** means

    Γ ⊢R m:p     Γ ⊢D m:q     and     Γ ⊬R m:q

for literal sorts p and q. In the same specification we prove two results.

1. Every gap contains a gap on a written subterm (f a) b in its real binder context. Its sorts may differ from the initial pair. There is a syntactic restriction on f given below. Equivalently, testing those calls suffices to exclude all gaps.
2. A condition on finite lists of domain sorts excludes gaps. More generally it suffices for the following implication for arbitrary T and U.

       Γ ⊢R m:T     Γ ⊢D m:U     imply     ∃ V, U ↠ V and Γ ⊢R m:V.

These statements allow infinite, nonfunctional specifications and arbitrary terms. The condition removes [C085 Conflict](../research/claims/C085.md). Gone and AtLambda are still open. Existence of a gap would refute EP in that system. Its absence alone does not supply an initial R assignment to every ordinarily typed term.

## The double application

Read a path in a term by entering the body of each lambda and the function of each application. Stop at a sort or a product. A variable does not count as a successful end. Read back out from that end, starting at depth zero. A lambda adds one. An application consumes one and cannot consume at zero. This is [Spine](../supplements/domain-lists/DomainSpine.lean). Every R assignment to a term with depth n consists of n literal products ending at a sort. Product reductions and substitution preserve that form.

If an R typing and a D typing of the same subject give nonconvertible assignments, such a path exists. Use induction on the written subject. A variable has convertible assignments by lookup. A sort or product gives the starting depth. For a lambda, convertibility of the body assignments would give convertibility of the full types. For an application, convertibility of the function types would give convertibility after instantiation. The function must have positive depth since it has an R product assignment. Thus a gap has depth zero.

[Gap.hit](../supplements/domain-lists/DomainDouble.lean) now uses strict descent on the size of the term.

* A sort cannot have a gap by the axiom rule in a valid context. A variable or lambda is impossible by the path calculation.
* At a product, if neither the domain nor the codomain has a gap then both ordinary premise sorts can be recovered in R. The ordinary product rule gives the requested assignment.
* At (λx:A.m) a, the path forces m to have depth zero. Invert the R application and introduction. The body has a literal sort p in R. The argument has an R assignment X with A ↠ X. Invert the ordinary typing. Its introduction gives a body assignment C and a formation of Πx:A.C. Erase sort labels in both body typings and use uniqueness in the one-sort system. Pull back the reduction to see C ↠ q′ for a literal sort q′. The ordinary application result forces q′ = q by substitution and confluence. Ordinary subject reduction on C provides the axiom for q in the product formation. Convert the body assignment to q in D. Unless the annotation or the body already has a gap, recover the two needed R typings. Form Πx:A.q with the ordinary rule, introduce the lambda and reduce its assigned domain to X. Apply to the original argument. This contradicts the gap.
* The only remaining possibility is (f a) b with f of depth two. We stop with the actual gap there. More applications can occur in f.

The [Hit relation](../supplements/domain-lists/DomainDouble.lean) never enters an argument, takes a reduction of the subject or changes a binder declaration. Under a body it adds the written declaration. In particular, this is a criterion **within the given system** for switching literal sorts. [ProductHead.someSort](../formal/FrontierResearch/ProductHead.lean) lets the initial R assignment be arbitrary if the ordinary target is a sort.

## The first failure of a product formation

Use [SortRecovery.Compare](../supplements/sort-recovery/Recovery.lean). It allows convertible assignments, or the following alternative. T is a chain of products ending in p. Replacing just p by q gives W with exactly the same product domains. We require Joint(p,q), W convertible to U, and Γ ⊢R m:W. [Joint](../formal/FrontierResearch/SortPaths.lean) includes the diagonal and pairs of axiom targets of one sort. It also joins outputs of two rules with corresponding inputs already joined. Comparison suffices for the displayed implication by confluence and R reduction.

If comparison fails, [locate](../supplements/domain-lists/DomainLocate.lean) follows the subject. Lookup and axioms suffice at variables and sorts. At a product use comparison on both premises. At an application, comparison for the function suffices because the literal domain has been retained and the original R argument fits. At a lambda compare the annotation and the body. If both comparisons work but the whole comparison fails, we have a [critical lambda](../supplements/domain-lists/DomainSite.lean), say λx:A.m, with the following properties in its actual context.

* The R introduction uses Πx:A.B and the ordinary introduction uses Πx:A.C. The body has B in R and C in D.
* The body already has a second R assignment W obtained by changing only the terminal sort of B. We have W ≡ C. The product Πx:A.W has **no** R sort, since a single such formation would suffice for introduction and comparison.
* The annotation A already has both needed sorts in R.

This is a necessary condition for failure of the displayed implication. A missing formation at the literal W alone does not show failure. An assignment below W might still work.

## Replaying the product rules

[Forms(p,xs,s)](../supplements/domain-lists/DomainPaths.lean) means that starting with some axiom p:r and reading domain sorts xs from right to left, product rules give output s. The first entry of the written list is the outermost domain. Match two lists pointwise by Joint. Require the following for all choices of labels, outputs and finite lists.

    Joint(p,q), Joint(i,j), Match(xs,ys),
    Forms(p,i::xs,s), Forms(q,j::ys,t)
       imply   Forms(q,i::xs,r) or Forms(q,j::xs,r) for some r.

This is CompatibleLists. At a critical lambda the two introductions yield the two premise lists. To see this for the ordinary one, join W and C and use ordinary subject reduction on C. Invert at the common product. Where an inner domain L was reduced to L′, its R sorting at L lets us restore the ordinary binder from L′ to L. The variable has the old declaration there by ordinary conversion. Recurse on the codomain under that binder. This [calculation](../supplements/domain-lists/DomainReplay.lean) records the precise R typings of the original domains. Their corresponding ordinary input sorts are Joint by conversion.

Now keep every recorded inner R domain sorting, choose i or j on the outside, and replay the new rules. Any final sort will do. This forms Πx:A.W, a contradiction. Without the condition, a failure requires p ≠ q and xs ≠ ys. Hence at least one internal domain and at least two products are necessary. The body has two nonconvertible R assignments. Its written spine depth equals the length of xs. The enclosing lambda thus has depth at least two. [DomainPeak](../supplements/domain-lists/DomainPeak.lean) tracks the path up to a sort assignment, where the depth must be back at zero. This syntactic conclusion and the gap on a double application above are separate results.

## Scope of the table test

* AxStable implies CompatibleLists by replaying the original rules with the same axiom target.
* It also suffices that jointly possible first inputs of product rules always agree. Then xs = ys and the ordinary list already works.
* The [opening table](../supplements/domain-lists/DomainTable.lean) satisfies this last condition. Its first two rules give Joint(1,0). The axiom rows differ. A possible application at either of these sorts exists on domain sort 0. Comparing 011 with 000 would require 010 for [CloudPilot23.Compatible](../supplements/CloudPilot23.lean). The same pair gives an active self-loop for [CofinalSort.Ranking](../supplements/persistent-sorting/CofinalSort.lean). Thus none of those three tests covers the table. Only the implication from AxStable was proved in general.

For the separate [sort-lift graph](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/cb78176d40954e5e95e8c88d6c9815a8f48d5203/notes/2026-12-14-sort-lift.md), 001 and 011 have equal output and different second inputs. Comparing with 000 gives a changed loop at (1,0). The missing rule is 010. This graph calculation is independent of the proof of recovery above.

The remaining question is how far the alternative body assignment can be reduced before the outer product is formed. A proof using only the unchanged list of domains may ask too much.
