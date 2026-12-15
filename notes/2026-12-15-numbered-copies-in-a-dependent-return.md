# Numbered copies in a dependent return

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7743162194) · [Problem](../research/problem.md)

**Main result, ordinary proof.** Even when a lambda body computes to a lambda, an R proof can be forced to keep its assigned type short of a product. [Test eight](#eighth-test-what-is-forced-on-r-proofs-themselves) gives a closed R-sorted example in ★. This necessity persists in every R proof at every reduct. The [projection lemma](#kernel-check-of-the-four-cases) used in the proof is checked separately in Lean for arbitrary specifications. The earlier tests show what can and cannot be done with different costs on copies of a supplied argument. Historical postponement remains **open**.

## Route before investigation

Combine [the indexed rules](2026-12-15-retaining-the-assignments-of-lambda-bodies.md#sixth-test-charge-the-supplying-application-instead) with [synchronized copies](2026-12-15-independent-copies-of-a-declaration.md#sixth-test-support-any-finite-β-computation). Test the [dependent return](2026-12-15-retaining-the-assignments-of-lambda-bodies.md#the-actual-supplied-function-and-a-dependent-result) first. Try to support this comparison with different numbers in the two copies. Then look for an argument independent of the width. The target is one auxiliary derivation providing both an R typing and enough reductions for the actual required comparison. Try to force agreement through a dependent index or transfer a proof through arbitrary comparisons. Check [C018](../research/claims/C018.md), [C089](../research/claims/C089.md), [individual domains](2026-12-15-domains-for-individual-uses.md), the [head probes](2026-12-15-conversions-needed-by-the-probes.md) and the [paired-binder limit](2026-12-14-head-test-limit.md). Pivot after at most eight unsuccessful attempts.

## First test. Simultaneous substitution

Fix a positive width w. Use the numbered syntax, including the option of freezing an application or a lambda. At either binder introduce one group of names x₀,…,x_{w−1}. First use a **single** declaration A for all of them, weakened appropriately. At application use a vector of w arguments aⱼ with equal erasures, written f @ᵢ ⟨aⱼ⟩. Erasure forgets numbers and frozen tags, merges each group of names and retains argument zero. Require this coherence everywhere, before substituting for any external names and under every binder. A single argument written in place of a vector denotes its constant repetition.

Contract (λᵏx:A.b) @ᵢ ⟨aⱼ⟩ if i ≥ k. The result simultaneously replaces xⱼ by aⱼ in b. Use compatible reduction, always stepping at the same erased address in every representative of the address. In particular a step *inside* an argument needs every copy to permit the step, even if the copies have different numbers. A frozen constructor only prohibits its own participation in a root contraction. Denote these steps by ↝ and conversion by ≈.

The [proof for synchronous steps](2026-12-15-independent-copies-of-a-declaration.md#synchronous-steps) applies. In brief, an erased schedule of parallel contractions is allowed when all representatives of each selected pair permit the step. Union of two schedules is still allowed. To go from a subset to the union, at a common root contraction do the remaining work in the substituted arguments at each use before the residual steps of the body. The addresses depend only on the erased trees and the schedules. The particular index at a use does not matter since all representatives of each argument step had permission. At a retained root use congruence and if necessary contract after the inner work, since the numbers on both surviving nodes are unchanged. This gives the parallel diamond and confluence. Substitution of coherent vectors preserves steps, and reducing such a vector synchronously induces a path in the substituted expression by doing the same work at every use. Product comparison projects to the respective fields.

Use the [strong and weak rules](2026-12-15-retaining-the-assignments-of-lambda-bodies.md#eighth-test-allow-arbitrary-comparison-at-an-application-that-need-not-compute) with these changes.

* All group members have the same level, zero at a product or frozen lambda and n−k at a numbered lambda. Still check the assignment of the body at n−1, under the same group as for the body.
* A numbered application uses **all** argument proofs strongly at the one domain, all at level n−i. A frozen application uses all weakly at n, comparing each assigned type with the domain after erasure by ordinary conversion. Both substitute the full vector in the return.
* Strong assignment changes use only ≈. The weak rule T ≼ V tests every coherent substitution ρ into further groups. For every Tρ ↝* L require Vρ ↝* K with |L| ↠ |K| for some K. Both strengths can use ≈. These rules put no validity condition on raw telescope lookups.

Exactly the same inference theorem holds. Rename and lower levels groupwise. Increase n with old levels as before. Substitute a vector of strong proofs at the declared level simultaneously, using the corresponding member at lookup. This gives preservation at a permitted root since n−i ≤ n−k. Projection gives the conversion needed at the common domain. At an argument step use the path on the vector instance of the codomain. Inference in an R-valid erased telescope takes the zeroth proof at application. At a numbered application join the decorated domain replies, then erase to reduce the ordinary assignments. At a frozen one just join the erased domain and argument assignments by ordinary confluence. The return is right since all actuals erase identically. A lambda extends the R context by one variable at the common domain. Its assignment premise decreases n, so we can follow the reduction obtained on the body assignment and infer its exact R sorting. The weak change uses the identity substitution on the inversion reply. Thus any proof at a sort gives that same R sorting, with no global bound on the number of computation steps.

## Second test. Two copies resolve the previous conflict

Recall the [first example](2026-12-15-retaining-the-assignments-of-lambda-bodies.md#seventh-test-a-conflict-forced-by-one-supplied-expression) in ★, also available with e in Ω⁺.

    M = e → e                         j = λz:e.z
    D(X) = Πu:(e → X).Πk:((e → X) → e).k (λh:e.u e)
    C = λH:M.λx:e.D(H x)
    p = λc:(M → M).c (c j) e         S = p C        N = D(D(e)) .

Use width two. Unless indicated otherwise, use index zero, constant vectors and number zero. In Cₐ, for a = 0,1, put 1 on λH, a+1 on λx and a on **both** H x applications. Give p the body c₀ @₁ (c₁ @₁ j) @₂ e with 1 on λc. Use the term

    p @₁ ⟨C₁,C₀⟩ .

All the indicated typings are strong at sufficiently large n. To check, the sorting of the assignment at λh needs H @ₐ x one level lower. It uses H at one level below its declaration site and x at a+1 levels below. This accounts for the chosen numbers. All other uses cost no more for these two names. The other stored assignments in Cₐ are e or closed products. The use of c₁ costs 1 and the other use of c costs zero. Thus both C proofs have the common assignment M → M. Taking n = 10 more than covers all subtractions.

The outer C₁ receives C₀ j and e. Its H @₁ x uses just the number needed to apply the second lambda of C₀ to e. The latter uses j @₀ e. All the reductions to N are permitted. Under D the repeated representatives of each call are identical. The result has the default decoration. This recovers also the dependent call with Y(X) = Πt:X.P t from the previous test. Use default decorations on P:N → e, v:N, k:P v → e and y:Y(N). In Y(S) use the decoration of S just constructed. Convert t:S to N to form P t and use v at S to type z v for z:Y(S). The abstraction λz:Y(S).k (z v) at number zero can be strongly applied at number zero to y by Y(S) ≈ Y(N). Thus the very same actual comparison and the requested step are supported in one proof.

## Third test. Put the cost in the assigned type

All copies above had the same function type M → M, independently of the costs inside D. For the new example write

    M = e → e                           j = λz:e.z
    U(T) = (e → T) → T                 Y = ΠH:M.Πx:e.U(H x)
    C = λH:M.λx:e.λu:(e → H x).u e
    L(c,t) = Πg:(U(t) → e).g (c j t)
    K(c) = λt:e.L(c,t)
    p = λc:Y.Πg:(U(L(c,e)) → e).g (c K(c) e)
    S = p C .

Use e:e and (e,e,e). Every definition is literal syntax with fresh binders. Both C and p are closed normal. In R the assignment of C is Y. Indeed under H,x the call H x has assignment e, so the assignment H x of u e already has its sorting. Under c:Y and t:e the term c j t has assignment U(j t) reducing to U(t). Thus L(c,t) has sort e, K(c) has assignment M and c K(c) e has assignment U(K(c) e) reducing to U(L(c,e)). This sorts the body of p and gives p the assignment Y → e. The application S has R sort e.

Set

    B(T) = Πg:(U(T) → e).g (λu:(e → T).u e)
    N = B(B(e)) .

Then S ↠ N. First L(C,t) reduces to B(t) by C j t ↠ λu:(e → t).u e. Similarly C K(C) e reduces to λu:(e → B(e)).u e. All of N is normal. Its R sorting follows from the same formation calculation as for D.

### Claim

**For every finite positive width, no weak typing of a decoration of S at any level permits reduction to any decoration of N.** This is about the common declaration rule of test one.

Follow the argument of the outermost g in the product reached from S. It is useful to specify why all the following contractions are forced, even if internal computations are done first.

1. The only initial redex is p C. Its required contraction forces a strong typing of every Cⱼ at the same declared domain of p, up to ≈. Indeed this application and lambda must have numbers. Strip the final changes, invert the strong application and lambda and project the product comparison.
2. In the argument of g a copy of C must take K and e to reach the displayed lambda on u. The neutral g keeps the argument. Choose one representative. Call the copy used here the first copy. Its λH and λx must be numbered. Under λu in the resulting argument the domain of u is e → T with T coming from the application H x in that copy. This position must become B(e). Write i for the number on that application. It must be numbered since H receives a representative of K, whose lambda must be consumed at this application. Let b be its lambda number, so i ≥ b. Whether the application is performed before or after supplying e does not affect this bound.
3. This K has body L(c,t). To reach B(e), the rigid inner g must be given a literal lambda. Therefore a call c j t in K must in turn use another copy of C, possibly the same index. Choose a representative and write d for the number on the application to t. The second copy must consume j and then take the actual at d. If k is its number on λx, then d ≥ k. These facts remain necessary if the call contracts under the lambda on t before it is supplied. The occurrence of t is in a vector argument at cost d in the original strong proof of the numbered K. Hence b ≥ d by the lookup rule. Any intervening costs only strengthen the inequality.

For the two selected copies, their strong assignments must compare with products of the form

    ΠH:M.Πx:e.Πu:(e → Hₐ @ᵢ ⟨xⱼ⟩).T

using the indices and numbers chosen in each copy's literal annotation, and some T. Here each component of the indicated vector can select any x index. Invert the two numbered lambdas. Their bodies are strong. In particular the introduction of the third lambda gives its exact written domain, even when that last lambda is frozen. No strong assignment changes except ≈ are allowed. Projecting through the products of the two common assignments identifies the indicated domain by confluence. It is normal in the open scope, so the number i is **the same in the second copy**.

Let r be the introduction level at this second λx. Its body assignment has a weak sorting at r−1. By confluence with the displayed product, it reduces to a product with this exact domain, since nothing in the open domain can reduce. By subject reduction and inversion of the weak product sorting, Hₐ @ᵢ ⟨xⱼ⟩ has a weak sorting at r−1. In the application every x lookup must thus be possible at r−1−i. Hence r−k ≤ r−1−i. But this gives

    k ≥ 1+i ≥ 1+b ≥ 1+d ≥ 1+k .

This proves the claim. The proof using just the sorting at λx, rather than trying to force the final assignment of u e through a weak change, came from independent review. It does not need uniqueness in ordinary typing or functionality of the tables.

## Fourth test. Give the uses distinct domains

Use [individual domains](2026-12-15-domains-for-individual-uses.md#first-test-one-sorting-for-several-domains) as well. Both binders now have a vector of domains with identical erasures, only entry zero requiring its sorting in the binder rule. At a lambda use the same vector in the assigned product. The variables xⱼ use their respective entries. At numbered applications argument j must have the jth domain. Domain steps synchronize just as argument steps do. There is still just one number for the entire lambda and just one for the application. We keep precisely the strong and weak changes of test one. The proof of test one adapts as in the linked proof. Product projection supplies all the corresponding comparisons. A change in a vector transports every premise under its group. At restoration every name in the group is interpreted by the same variable with the type justified by the zeroth sorting, since the erased domains coincide. In particular no equality of the numbers of these domains is now required.

This too changes the result. Here is a width two proof for S of test three. Use defaults as in test two, now including repeated domains.

* Write Yₐ,Cₐ with every H x written H₀ @ₐ x₀. In Cₐ put 1 on λH and a+1 on λx. Both Cₐ:Yₐ are strong. At λu the assignment H₀ @ₐ x₀ sorts one level lower, and at λx the product U(H₀ @ₐ x₀) sorts one level lower. This uses exactly the indicated allowances. At λH the assigned product over x sorts one level lower, where x is now a product variable of level zero.
* Use ⟨Y₁,Y₀⟩ at λc. In every L put c₁ @₁ j @₁ t and give λt in K the number 1. Both occurrences of t in U(t) use a product domain or codomain with no further charge. The other use of t costs 1. The numbered return U(j @₀ t) reduces to U(t). The spelling L(c,e) specializes the same formula.
* In the outer argument of g put c₀ @₁ K @₂ e. Its assignment reduces to U(L(c,e)) because the call on K in that assignment has number 1. Give λc the number 1, sufficient also for c₁ inside K. Supply ⟨C₁,C₀⟩ at number 1. An initial level of 16 suffices. All other costs are zero and all the result types at intervening lambda sortings not already discussed are e or closed products.

Thus the proof is strong at e. The required path uses C₁ at K and e, then K at number 1. The inner calls use C₀ at j and t and j at number zero. Identical representatives in each vector support the internal reductions together. The resulting N has the default decorations. In particular this is a second strict difference **on a required computation**. As before a single application with real dependent result can impose precisely this demand. Take

    V(X) = Πt:X.P t
    P:N → e,   v:N,   k:P v → e,   y:V(N)
    (λz:V(S).k (z v)) y .

In the one-domain version, permitting this root requires S ≈ N and a weak sorting of S. In the individual-domain version take the just constructed proof on S and default decorations elsewhere. The same comparison and typing calculation as in test two works. This separates the two methods even when we ask to enable only one step.

### Focused R check

In ★ the following input uses [Certify](../formal/FrontierResearch/Certify.lean) to check S and N of test three and the dependent control closed by products. P in the code of the dependent test is the bound variable with the indicated de Bruijn index. In the theorem statement P denotes the specification. The source library uses s for the sole sort.

```lean
import FrontierResearch.Certify
namespace FrontierResearch.CopyControl
open Tm Loop
open Delay (P)
def M := arr s s
def U (t : Term) := arr (arr s t) t
def j := lam s (var 0)
def Y := pi M (pi s (U (app (var 1) (var 0))))
def C := lam M (lam s (lam (arr s (app (var 1) (var 0))) (app (var 0) s)))
def hold (t a : Term) := pi (arr (U t) s) (app (var 0) (a.ren Nat.succ))
def L (c t : Term) := hold t (app (app c j) t)
def K (c : Term) := lam s (L (c.ren Nat.succ) (var 0))
def p := lam Y (hold (L (var 0) s) (app (app (var 0) (K (var 0))) s))
def S := app p C
def B (t : Term) := hold t (lam (arr s t) (app (var 0) s))
def N := B (B s)
def test (X : Term) := pi (arr N s) (pi N (pi (arr (app (var 1) (var 0)) s)
  (pi (pi N (app (var 3) (var 0)))
    (app (lam (pi X (app (var 4) (var 0)))
      (app (var 2) (app (var 0) (var 3)))) (var 0)))))
theorem sorts : R P [] S s ∧ R P [] N s ∧ R P [] (test S) s :=
  ⟨Certify.certificate (k := 32) (by rfl), Certify.certificate (k := 32) (by rfl),
    Certify.certificate (k := 32) (by rfl)⟩
#print axioms sorts
end FrontierResearch.CopyControl
```

Lean reported propext and Quot.sound. The numbering and impossibility claims are ordinary proofs, outside this check.

## Fifth test. An unbounded demand from a lambda in a domain

We now test the **individual-domain** version at arbitrary width. Work first with **all comparisons by ≈**, so no weak changes or arbitrary erased comparisons are used anywhere. Frozen nodes are allowed in this version, but argument j even at a frozen application must be typed at its respective decorated domain Aⱼ up to ≈. The two strengths thus coincide. Call this an exact comparison proof. The names in a group and the numbers are not fixed beforehand. A computational obstruction for all widths should not depend on the number chosen for a particular syntactic application.

Here is a property of an ordinary raw expression W. In W select an occurrence of

    λd:e.r .

Evaluate r by ordinary weak-head reduction, including any steps forbidden by numbers in a proposed proof. Require an answer

    λa:Q.b

with another selected occurrence λd:e.r′ within Q. Repeat from that occurrence with all its enclosing binders in scope. No arbitrary computation within Q is allowed before selecting. Consider the existence of such an infinite sequence. We shall actually give a W with this property **for every reduct**, allowing a new choice there.

**Lemma, with the persistence condition below.** No W with this persistent property has an exact comparison proof of any assignment, at any finite width or level. The contexts can be arbitrary scoped raw telescopes.

First ignore levels and level conditions in the exact comparison system, keeping the numbers, every argument proof, the assignment equalities and the original conversion relation ≈. In this system substitution of a well-typed coherent vector holds by induction. Ordinary weak-head steps preserve the exact assignment, even if their numbered pair would not permit the step. Indeed the pair at the root can be contracted in the syntax regardless of its decorations, using the vector substitution. Strip final comparisons on the function, project through the products, convert the actuals to the respective written domains and substitute in the body. Convert back at the instantiated return. Under remaining applications only the function changes, so the old assignments suffice. This unrestricted preservation uses **only** the head spine. At an argument position the changed operands need not compare. The result erases to the ordinary weak-head calculation. In particular a head lambda gives a comparison of the old assignment with a product on its actual domain vector.

Now in a numbered proof locate a proof of the selected lambda, at some level n. One can always follow the written erasure by taking argument and domain zero where necessary, and levels never increase on the way. Strip assignment changes. There are a proof of r at some B and a proof sorting B at n−1. Use the preceding paragraph on **just the proof of r**, with the levels forgotten, to obtain

    B ≈ Πa:⟨Qⱼ⟩.D                       |Q₀| = Q .

By confluence, B has a permitted reduct to a product whose zeroth domain is a permitted reduct of Q₀. Use the original numbered sorting of B at n−1 and permitted subject reduction to this product. Now the next selected occurrence could have been erased by a reduction of Q₀. For the descent we therefore need the following precise strengthening of the property.

### Persistence needed in the lemma

Require that **every reduct of Q** has a next selection with the same continuing property. Formally take a set of occurrences λd:e.r in their scopes such that each member's body reaches a lambda, and for each reduct of its head domain there is a member occurring in that reduct. Use closure under renaming and weakening, or simply keep the actual intervening scopes. Require W to contain a member. The lemma uses this stronger condition. The single infinite sequence alone does not justify the preceding inference.

Under this condition, follow the new selection in the zeroth domain proof at n−1. Its level is at most n−1. Iteration contradicts the natural number bound, or equivalently choose the minimum level at a member among all exact comparison proofs. The proof uses no assumption that the ordinary head steps act on numbered proofs. It uses them on proofs with **all** level conditions removed, and keeps the level conditions on the separate sorting of B. No universal bound on the size or reduction behavior of any Q was needed.

## Sixth test. A closed ordinary realization in ★

The property with persistence is possible. Write in the ordinary syntax of ★

    Q(X,r) = Πg:((e → X) → e).g (λd:e.r)
    F(X,r) = Πa:Q(X,r).e
    f(X,r) = λa:Q(X,r).e

with fresh g,d,a. In X:e,r:X we have Q(X,r):e, F(X,r):e and f(X,r):F(X,r) directly. Use the [three-entry interpretation](2026-12-15-carrying-a-value-at-product-formation.md#first-test-a-telescope-with-two-ordinary-pairs). We give the instantiation and the operational argument, to make clear which expressions have to agree.

A source type A has entries A₀:e, A₁:(A₀ → e) × e and A₂:(Πx:A₀.C₁(A,x) → e) × T(A), with ordinary Church pairs and

    C₁(A,x) = (fst A₁) x × e            T(A) = snd A₁
    C₂(A,x,y) = (fst A₂) x y × snd y    r(A) = snd A₂ .

In particular r(A):T(A). A term t:A has entries t₀:A₀, t₁:C₁(A,t₀), t₂:C₂(A,t₀,t₁). Keep the original sort entries. Keep all the formulas for the product H = Πx:A.B except for the two second components. Use

    H₁ = ⟨λf₀:H₀.Π[x:A].C₁(B,f₀ x₀), F(T(A),r(A))⟩
    H₂ = ⟨λf₀:H₀.λf₁:C₁(H,f₀).Π[x:A].C₂(B,f₀ x₀,(fst f₁) x₀ x₁ x₂),
          f(T(A),r(A))⟩ .

Here H₀ is the ordinary zeroth product and [x:A] extends by the three entries. The first of the new second components has sort e. The other has precisely the type to which T(H) reduces. The first components and the operations on terms typecheck by the [dependent application proof](2026-12-15-carrying-a-value-at-product-formation.md#second-test-application-with-the-entire-dependent-codomain). In particular both nonzero components of an application project the operator's first field and pass **all three** argument entries. The first field in the last formula therefore has the required type, even with r(A) occurring in F. The zeroth product still uses only zeroth entries. All operations still commute with substitution and are congruent on the three components.

Use the [specific typed calculation M](2026-12-15-carrying-a-value-at-product-formation.md#a-typed-input-calculation) based on [C018](../research/claims/C018.md#a-loop-with-a-visible-identity). It uses just the stated typed operations, their beta and substitution laws and the two displayed equations for σ in that calculation. These still hold by the same beta steps, with our two new components at every product. The result is closed T₀:e and r₀:T₀ in ordinary ★. This appeal is to that explicit calculation, with its typed choices of all projections. It does not require a general coherence theorem about translating arbitrary derivations.

### Iterating the actual lambda domains

The source Mᵢ of that calculation has the ordinary head steps to Πz:Mᵢ₊₁.e. For the term r₀ and its actual successors this gives

    rᵢ ⇝ λa:Q(Xᵢ₊₁,rᵢ₊₁).e .

Indeed carry the [operational realizations](2026-12-15-carrying-a-value-at-product-formation.md#what-the-actual-head-sees) of entries 1 and 2. At a product Πz:A.B the second projection from entry 2 gives the literal f on the second projections of A₁ and A₂. In particular the suspended r is a projection of **entry 2** at the next source. At a source beta redex, projection of the first component of the translated lambda gives three binders, which consume the three actuals and reproduce the next realization by substitution. Head evaluation under trailing operands or a final projection preserves this simulation. Thus after reaching the product and selecting its field there is no preliminary evaluation of either input to f. The new domain is exactly Q on these particular projections. For the successor take the projection actually in its lambda body, without any replacement by conversion or identification of independent annotations. At each finite depth this term can carry on by the same argument. In ordinary typing generation at the reached lambda and formation of Q supply the typings of the actual fields, though the descent itself only needs syntax.

Let W = Q(T₀,r₀). It is closed of ordinary sort e. Every reduct contains the displayed lambda on d with body a reduct of r₀. Each reduct of rᵢ weak-head reduces to a lambda whose domain is a reduct of Q(Xᵢ₊₁,rᵢ₊₁), by projection of a head path over compatible reduction as in the [head calculation](2026-12-15-reading-a-shift-at-a-head-step.md#first-test-what-survives-a-change-of-the-expression). Every further reduct of this product still has codomain g (λd:e.r′), where r′ is a reduct of the weakened rᵢ₊₁. Thus the selected lambdas with those bodies, including their weakenings, give precisely the set required in test five. No reduct of W admits an exact comparison proof at any width.

## Seventh test. The same obstruction with a positive R proof

We can even require R sorting at the start. Use the [variable expansion](2026-12-15-supplying-an-argument-last.md#preparing-the-declarations-and-the-term) in ★ on all of W. At a variable use y with earlier expanded declaration A° write (λv:A°.v) y. Do not repeat expansion inside the inserted copy. Expand binder domains before bodies everywhere. Write W° for the result.

By the cited argument W° has a pair at e in the empty context, meaning an R assignment convertible to e, itself R-sorted. Hence W° has R sort e. The precise previous result used here is the full expansion, without exceptions. It checks the end of each path after all substitutions supplying pairs. A path passes up through lambda bodies and function positions, and starts again at domains, arguments and product fields. A start at a variable bound by a lambda on that path has an expanded declaration whose tests have already passed. Its assignment can be computed before supply by first products and actual substitution, because these end tests are closed under both operations. On the instantiated R proof one then needs only to join the domain at each application. Each new head v in the expansion is locally bound on the path. The bare argument y itself has no following operation on its path. Thus no failing end is possible by the [first failure calculation](2026-12-15-supplying-an-argument-last.md#sixth-test-where-can-a-request-first-fail). The theorem on ordinary realizations in test six did not require this extra result.

To follow the observation after expansion, distinguish just the inserted identity calls, erasing each to its argument until consumed. A step at one such call on the head spine merely removes the wrapper. Any old head path reaching a lambda can therefore still be followed, with the result erasing to the previous endpoint. For detail, first remove any wrappers on the current operator spine until the old next pair or the final lambda is visible. There are only finitely many at this stage and removing one strictly reduces size. Perform the corresponding ordinary contraction. The erasure still works by substitution, including substitution under the retained wrappers. Iterate over the old finite path. This calculation is on chosen syntax, with no claim about preservation of R by each step.

At every observed λa the domain still has the form

    Πg:G. P (λd:e.r′) ,

where P is g or its indicated identity wrapper and r′ erases at these marks to the next original value. One must check the position of the new wrappers. Track each emitted λa with its entire domain as a distinguished piece of syntax in the operational calculation of test six, with fields for the type input and suspended value. Before reaching it, that calculation only copies or discards such a piece. Expansion does not wrap a literal lambda, product or application. Inside the domain it can wrap g and variables in the two inputs. The g is bound locally and remains the same variable there. A wrapper around the **whole** emitted expression from an earlier substitution is removed on the spine. The suspended lambda is written in the original template, so it does not acquire a wrapper. Its unused d does not enter the inserted annotations since input names are older or have declarations weakened across it. This is the [marked head argument](2026-12-15-carrying-a-value-at-product-formation.md#keeping-the-value-observation-literal) with the displayed λa as output instead of a call. In particular it applies inductively to the **actual** suspended terms, independently of the contents of the annotations of the new identity calls.

The same shape holds at the initial W° without the outer λa. Every reduct of P still reduces to g. Thus there can be no lambda reduct of P, so the application to the suspension is retained through any compatible reductions, with the suspension itself a literal lambda. Use the same projection of a head calculation over reductions as in test six. We obtain persistence on every reduct of W°.

**Conclusion.** There is a closed term of R sort e in ★ such that **none of its reducts** admits an exact comparison proof at any numbers or width, even with individual domains. This is not an obstruction to the full weak system. Test one with all constructors frozen and weak reduction comparisons already includes the given R proof at width one. What fails is the extra freedom to type each argument at the compared domain in the syntax retaining its numbers. That freedom was essential to following an arbitrary head step after forgetting the levels.

## Eighth test. What is forced on R proofs themselves?

The preceding argument suggests a stronger question **without any numbers**. If a lambda body reaches a lambda by ordinary weak-head evaluation, can one use a product for its assignment at the introduction? Ordinary typing can expose that product. In R it must be sorted there. This is a much more selective requirement than exposing the assigned type of every variable as in the [earlier control](2026-12-15-restoring-sort-names-along-products.md#third-test-even-a-depth-one-demand-at-every-lambda-is-too-strong). In the identity example of [C018](../research/claims/C018.md) the body variable does **not** head-reduce to a lambda.

**Theorem.** In ★ there is a closed W₁ of R sort e with the following property. In **every R proof of any typing of any reduct of W₁**, some abstraction is introduced with a body which reaches a lambda by weak-head reduction and a body assignment which is **not a product**. The proof can choose arbitrary reductions of the assignments. There is no qualification about how the proof was obtained.

At an introduction we mean the assignment B of the body used to form the actual Πx:A.B of that rule, before any further reductions of the product. We can use the original rules. A typing of a product exposes typings of both fields in proper subproofs by stripping assignment reductions and weakenings. When retaining a written occurrence under weakening one can work in the older scope of that proof, where the same raw computations hold. Alternatively use the equivalent presentation with lookup and explicit formation sortings and omit validity subtrees. In passing from the original presentation to this one, inversion and weakening do not alter the body assignments at the retained introductions.

### Choice of W₁

Make the expansion of test seven **selective**. On the original paths leave unwrapped a variable bound by a lambda on its own path, and also any variable whose path has no application. At every other variable use the usual identity with a **fully** expanded version of the earlier declaration. This is still ordinarily typed by conversion, since the two domain versions reduce to the same old declaration. It retains the end tests used for R sorting. Indeed inside inserted annotations one has the full expansion. At retained occurrences that were not wrapped, a local head or a path without an application cannot be the first failing end. At the other occurrences the new head is locally bound and the bare argument is alone on its path. This uses the same first failure result as in test seven, with the empty fixed prefix. Hence the resulting W₁ has R sort e.

This choice keeps the following syntax literal wherever used in the operational simulation. In a constructed pair the head k is bound by its own lambda on the path. The final R of L → M → R in its declaration stands alone on a product field path. In a second selector the y is locally bound. Thus we keep

    λR:e.λk:(L → M → R).k a b          λx:L.λy:T.y .

The letters L,M,T may stand for expanded expressions, and the two components a,b can also have expansions. The new wrappers in other positions still erase along the head runs as in test seven. In particular the outer g in a domain Q can have its wrapper. It cannot become a lambda.

### Which projections must be tracked

At each marked suspension on the uncontracted runs the original r has form

    p T (λx:L.λy:T.y) .

It is the projection of the second field from entry 2 of a realization of a source Mᵢ. Before any independent reductions in these arguments, p reaches a pair as above whose b is a **literal** λa:Q.e with a next suspension in Q. Each written T is itself the projection of the second field from **entry 1 of that same source**. It reaches a product Πa:Q′.e with a next suspension in Q′. The prime allows independent fillings in the two computations. Only this shape and continuation are required. All reducts of each such Q retain the next suspension with a reduced body, by the argument of test seven.

For clarity, these observations require tracking more than the arbitrary annotations in the head simulation alone. Use the following refinement on its marked product outputs.

* At a source product the field in entry 2 is f(T(A),r(A)) and that in entry 1 is F(T(A),r(A)). In **both**, the suspended r(A) is written as snd A₂ with the second type argument T(A) = snd A₁. This argument occurs twice in the notation for snd, once as the result type passed to the pair and once inside the selector. Both occurrences are retained in the marking. This also applies to r₀ in W.
* Mark these occurrences recursively in the translated inputs, with the source of A₁ and A₂ the same. When a simulated source contraction is performed, the corresponding three actuals replace the three variables. In particular the two marked expressions still have a common source, now with that source substitution made. This follows by the same simultaneous structural substitution calculation as for operational realizations. It does not ask two distinct fillings of a projection annotation to be equal. An input variable that is replaced receives the actual entries with their own markings.
* While following a source head calculation on entry 1 or 2, the first projections used for applications discard their extra fields. They do not compute in the retained pieces of a product output. In the final pair the second field at a source product has precisely the designated F or f form. Its operands are still untouched, except for the substitutions. The identity wrappers used in W₁ are at variable uses, so they do not change the displayed projection's application nodes, selector or final pair constructors. They remove themselves on the operator spine. One can check the substitution invariant after erasing the inserted calls as marked nodes. The output pieces just described are original written syntax transported by these substitutions. They are not read out of the full annotations inserted on identity functions, which the head simulation discards.

Thus whenever we choose either the first-entry projection as a type or the second-entry projection as a value, we may continue from its displayed suspension by the same argument. The underlying index increases by one. We do not require any typed equation between arbitrary realizations. From now on take all **reducts** of these particular projections and allow weakenings.

### A projection assignment calculation

Consider one such r. We show that **any product assigned in R to any reduct of r has a domain containing a next suspension**, with the body a reduct of another such projection. We use the first product of T and the lambda in b, as applicable. Here are the details for all phases of a reduction.

1. **Neither application of the projection has contracted.** The subject is p′ T₁ s′ with p′,T₁,s′ reducts of the three parts. In ordinary typing p′ must have type convertible to

       ΠR:e.(L′ → M′ → R) → R

   for some L′,M′. Indeed p′ still reaches a reduct of the displayed pair by projection of its head path. Use ordinary subject reduction and generation at the two lambdas and k a b. The last return is R itself up to comparison. This reasoning may start with the ordinary typing justified by the given R proof in its own context.

   Invert the R application proof twice. Let the product assigned to p′ be ΠR:A.B. The second product used comes by reducing B[T₁/R]. In the open context of R, B already compares by ordinary beta with a product whose return is the variable R. Let its first product be Πk:D.E. Then E ↠ R by product projection, confluence and normality of the variable. The head path to this product works unchanged on supplying T₁. By [first-product factorization](../research/claims/C038.md), the product used at the next application is a reduct of that first instantiated product. Thus **every** final assignment is below

       E[T₁/R,s′/k] .

   Since E weak-head reduces to the bare R, the displayed expression weak-head reduces to T₁. No intermediate product can stop this path. Hence any product reply is a reduct of the first product of T, by head projection over the reduction T ↠ T₁ and factorization once more. Its domain retains the next suspension.

2. **The first application has contracted.** At its contraction p has exposed a lambda, hence a reduct of the displayed pair by head projection. The remaining expression before consuming the selector is

       (λk:(L′ → M′ → T₂).k a′ b′) s′

   where T₂ is a reduct of the supplied T and b′ a reduct of b. In particular the final R of the open declaration was literal. The second field b in the operational pair ignores the pair's R and k. No compatible reduction can turn the variable head k into a lambda. At introduction of the applied lambda the assignment of k a′ b′ is a reduct of T₂ by the two applications of a lookup, with the two input binders unused in that return. A reduction of the product assignment and substitution of s′ therefore still give only reducts of T₂. The same factorization applies.

3. **The selector is in use.** The subject is now

       (λx:L′.λy:T₃.y) a′ b′        or        (λy:T₃.y) b′

   up to reductions in the indicated fields. T₃ is a reduct of the occurrence of T inside the selector. The x is unused, including in T₃. Invert the introductions, lookup of y, product reductions and applications in order. Every assignment reduces from T₃. This includes any reduction of the assigned domain before either application.

4. **The second field has been returned.** The remaining term is a reduct of the literal λa:Q.e. Every product assignment has domain a reduct of Q by introduction and product reduction. Thus this case too retains the suspension.

The cases exhaust compatible reductions. The first two contractions at the projection itself are forced in that order if taken, and an internal step leaves the indicated heads intact until the next contraction. Nothing here requires the intermediate expressions of that particular path to have R typings.

### Descent through actual introduction premises

In an R proof of any reduct of W₁, find the retained initial suspension. The occurrence is in visible syntax, hence its typing occurs in the proof, by the subterm premises of the rules. Strip any final assignment reductions and weakenings to its introduction. The body r′ reaches a lambda by projection of the head path. If its chosen assignment B is not a product, we have found the required introduction. Otherwise by the four cases the domain of B contains a next suspension. The formation premise at this very introduction types the **subject** Πd:e.B, so it types this next suspension in a proper subtree. Repeat there. Every move passes to a strict subproof. Consequently some move must stop on a nonproduct assignment. Ordinary subject reduction and generation at the body's head lambda show that this assignment nevertheless has a product reduct. In particular its outer constructor must be application.

The example therefore requires deferral even on a body known to expose a function. This removes the explicit calculus of costs, choices of argument copies and any hypothesis about unrestricted head preservation from the negative statement. In particular this is a constraint on R proofs themselves, not merely on a strategy trying a fixed product or inspecting every variable. It says nothing against R proofs that take advantage of the deferral. One exists at W₁.

### Kernel check of the four cases

The Lean result projection below is the whole projection assignment calculation, for any PTS. Use a pair operator p with a head path to

    λR:K.λk:(L → M → R).k a (λv:X.b) .

Allow **different** T and Z in p T (λx:D.λy:Z.y). Suppose T has a head path to Πu:U.V and Z to Πw:W.E. Then for every reduct with any R product assignment Πt:A.B in Γ we have

    U ↠ A   or   W ↠ A   or   X ↠ A .

All displayed inputs other than the applications under the two binders of the pair are written in the outer scope, with b in the extension by v. There is no assumption on Γ or on prior typings of p or the two inputs. In particular the proofs about p in the first case use only the actual R typing after the requested reduction.

Run this as one Lean input. Replace the line `-- reuse` by [lines 22–27](../formal/FrontierResearch/WeakHead.lean#L22-L27) then [33–103](../formal/FrontierResearch/WeakHead.lean#L33-L103) of WeakHead.lean verbatim, so that its private simulation proof is available for the bare variable case of head standardization. The other imported results include [head factorization](../formal/FrontierResearch/TwinStream.lean#L42-L48), [application generation](../formal/FrontierResearch/Pair.lean#L33-L52) and [tracking through a supplied selector](../formal/FrontierResearch/FixedPredicateTrack.lean).

```lean
import FrontierResearch.HeadFrame
import FrontierResearch.FixedPredicateTrack
namespace FrontierResearch.WeakHead
open Tm TwinStream
universe u
variable {S : Type u} {m n v w f a b A B : Tm S}

-- reuse
theorem returnVar (r : Red m (var 1)) : Head m (var 1) := by
  have h : Sim m (var 1) := r.preserve (Q := Sim m) (fun d t => d.after t) (.id _)
  clear r
  generalize e : var 1 = z at h
  induction h with
  | var => cases e; exact .nil
  | head t _ i => exact .cons t (i e)
  | _ => cases e
end FrontierResearch.WeakHead

namespace FrontierResearch.SecondReply
open Tm TwinStream HeadFrame Uniqueness
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {p T t s A B U V X L M a b : Tm S}

theorem plug (h : Conv A B) (t : Tm S) : Conv (A.inst t) (B.inst t) := by
  obtain ⟨_, u, v⟩ := h.join
  exact .trans (.red (u.sub (single t))) (.symm (.red (v.sub (single t))))

theorem openPath (h : R P Γ p (pi A B))
    (r : Red p (lam X (lam (pi L (pi M (var 2))) (app (app (var 0) a) b)))) :
    ∃ D E, Head B (pi D E) ∧ Head E (var 1) := by
  cases view (Subject.reduction (Subject.sound h) r) with
  | abs d _ c =>
    have q := (piParts c).2
    cases view d with
    | abs g _ y =>
      have z := y.trans q
      cases view g with
      | app f _ l =>
        cases view f with
        | app k _ i =>
          cases view k with
          | varAt u w =>
            cases u
            have m := (piParts w).2
            have n := (piParts ((plug m a).trans i)).2
            have v : Conv (var 1) _ := (plug n b).trans l
            obtain ⟨_, o, t⟩ := z.join
            obtain ⟨_, _, rfl, _, _⟩ := o.pi_inv
            obtain ⟨D, E, e⟩ := readyOf (WeakHead.standard t)
            have cv := (piParts (z.trans (.red e.red))).2
            obtain ⟨_, j, r⟩ := (v.trans cv).join
            have eq := j.preserve (Q := fun a => a = var 1) (by
              intro a b c g; subst a; cases g; rfl) rfl
            rw [eq] at r
            exact ⟨D, E, e, WeakHead.returnVar r⟩

theorem reply (h : R P Γ (app (app p t) s) (pi A B))
    (pair : Red p (lam X (lam (pi L (pi M (var 2))) (app (app (var 0) a) b))))
    (path : Head T (pi U V)) (r : Red T t) :
    Red U A := by
  obtain ⟨_, _, f, _, a⟩ := Pair.appInv h
  obtain ⟨_, _, g, _, b⟩ := Pair.appInv f
  obtain ⟨_, E, l, v⟩ := openPath g pair
  have q := (mapHead l (single t)).factor b
  obtain ⟨_, _, eq, _, z⟩ := q.pi_inv
  cases eq
  have w : Head ((E.sub (lift (single t))).inst s) t := by
    have m := mapHead (mapHead v (lift (single t))) (single s)
    change Head _ ((t.ren Nat.succ).inst s) at m
    rw [inst_ren_succ] at m
    exact m
  have d := path.factor (r.trans (w.factor ((z.sub (single s)).trans a)))
  obtain ⟨_, _, e, y, _⟩ := d.pi_inv
  cases e
  exact y

open FixedPredicate
open NormalReturn (arr)
open ActualIdentity (ident)
open ContextStep (sh)
variable {D E m n K W : Tm S}

def Claims (P : Spec S) (Γ : List (Tm S)) (m U W X : Tm S) :=
  ∀ {n A B}, Red m n → R P Γ n (pi A B) → Red U A ∨ Red W A ∨ Red X A

theorem span (head : Head m (lam K b))
    (pre : ∀ {f g A B}, Red m f → Red a g → R P Γ (app f g) (pi A B) →
        Red U A ∨ Red W A ∨ Red X A)
    (after : Claims P Γ (b.inst a) U W X) : Claims P Γ (app m a) U W X := by
  intro _ _ _ r h
  obtain ⟨_, _, i, j, c⟩ := Root.fromApp r
  rcases c with rfl | ⟨_, _, rfl, y⟩
  · exact pre i j h
  obtain ⟨_, _, eq, _, z⟩ := Root.fromLam (factor head i)
  cases eq
  exact after (((Root.arg _ j).trans (z.sub _)).trans y) h

theorem applyResult (path : Head T (pi U V))
    (track : Track P Γ m (arr L T)) (r : Red m n)
    (h : R P Γ (app n a) (pi A B)) : Red U A := by
  obtain ⟨_, _, f, _, c⟩ := Pair.appInv h
  obtain ⟨_, _, eq, _, q⟩ := (track r f).pi_inv
  cases eq
  have y := (q.sub (single a)).trans c
  change Red ((T.ren Nat.succ).inst a) _ at y
  rw [inst_ren_succ] at y
  obtain ⟨_, _, eq, d, _⟩ := (path.factor y).pi_inv
  cases eq
  exact d

def takeSnd (D T : Tm S) := lam D (ident (sh T))
def push (L M T a b : Tm S) :=
  lam (arr L (arr M T)) (app (app (var 0) (sh a)) (sh b))

theorem undo (x y : Tm S) : (sh x).sub (single y) = x := inst_ren_succ _ _
theorem selected (a D T : Tm S) :
    Track P Γ (app (takeSnd D T) a) (arr T T) := by
  have k : Track P Γ (takeSnd D T) (pi D (arr (sh T) (sh T))) :=
    abstraction (fun _ => trackId _)
  have l := k.call (a := a) .nil
  simp only [inst, ident, sub, NormalTelescope.arrSub, undo, lift] at l
  intro n U g d
  exact l (trackId _) g d

theorem moveArr (L T : Tm S) :
    (arr L T).ren Nat.succ = arr (L.ren Nat.succ) (T.ren Nat.succ) := by
  simp only [arr, ren, ren_ren]
  rfl

theorem stay (L M T a b : Tm S) :
    Track P Γ (push L M T a b) (arr (arr L (arr M T)) T) := by
  apply abstraction
  intro X r
  have v : Track P (X :: Γ) (var 0) (sh (arr L (arr M T))) :=
    fun g d => (r.ren _).trans (variableAt .zero g d)
  rw [sh, moveArr, moveArr] at v
  have w : Track P (X :: Γ) (app (var 0) (sh a))
      ((sh (arr (sh M) (sh T))).inst (sh a)) := v.neutral .nil (fun p => by cases ExtraArgument.Fixed.NF.var.frozen p) (sh a)
  rw [sh, inst_ren_succ] at w
  have q : Track P (X :: Γ) (app (app (var 0) (sh a)) (sh b))
      ((sh (sh T)).inst (sh b)) := w.neutral .nil (fun p => by
    obtain ⟨_, e, _⟩ := ContextForce.spine p
    cases e) (sh b)
  rw [sh, inst_ren_succ] at q
  intro n U g d
  exact q g d

theorem field (D X b : Tm S) : Claims P Γ (lam X b) D W X := by
  intro _ _ _ r h
  obtain ⟨_, _, rfl, d, _⟩ := Root.fromLam r
  obtain ⟨_, _, a, _, _⟩ := Repair.generation h
  obtain ⟨_, _, e, v, _⟩ := a.pi_inv
  cases e
  exact .inr (.inr (d.trans v))

theorem afterSelector (path : Head T (pi W V)) (D a b : Tm S) :
    Claims P Γ (app (app (takeSnd D T) a) (lam X b)) U W X := by
  have v : Head (app (takeSnd D T) a) (ident T) := by
    apply Head.cons .root
    simp only [inst, ident, sub, undo, lift]
    exact .nil
  intro n A B y d
  refine span v (fun r _ h => .inr (.inl (applyResult path (selected a D T) r h))) ?_ y d
  exact field _ _ _

def pairAt (L M a b : Tm S) :=
  push (sh L) (sh M) (var 0) (sh a) (sh b)
theorem send (L M a b T : Tm S) :
    (pairAt L M a b).inst T = push L M T a b := by
  unfold pairAt push inst
  simp only [sub, NormalTelescope.arrSub, undo, single, lift, sh,
    sub_ren_succ]

theorem pairAgain (v : Head p (lam K (pairAt L M a b))) (r : Red p m) :
    ∃ X L' M' c d : Tm S, Red m
      (lam X (lam (pi L' (pi M' (var 2))) (app (app (var 0) c) d))) := by
  obtain ⟨_, j, w⟩ := (Conv.trans (Conv.red r).symm (Conv.red v.red)).join
  obtain ⟨_, _, rfl, _, w⟩ := Root.fromLam w
  obtain ⟨_, _, rfl, u, y⟩ := Root.fromLam w
  obtain ⟨_, _, rfl, _, u⟩ := u.pi_inv
  obtain ⟨_, _, rfl, _, u⟩ := u.pi_inv
  cases ExtraArgument.Fixed.NF.var.frozen u
  obtain ⟨_, _, rfl, _, _⟩ := ContextForce.rigid y
  exact ⟨_, _, _, _, _, j⟩

theorem projection {Z : Tm S} (v : Head p (lam K (pairAt L M a (lam X b))))
    (path : Head T (pi U V)) (inner : Head Z (pi W E)) (D : Tm S) :
    Claims P Γ (app (app p T) (takeSnd D Z)) U W X := by
  have w := (v.left T).trans (Head.cons .root .nil)
  rw [send] at w
  intro n A B u d
  refine span w ?_ ?_ u d
  · intro f g A' B' r _ k
    obtain ⟨_, _, l, q, t⟩ := Root.fromApp r
    rcases t with rfl | ⟨_, _, rfl, z⟩
    · obtain ⟨_, _, _, _, _, m⟩ := pairAgain v l
      exact .inl (reply k m path q)
    · obtain ⟨_, _, e, _, j⟩ := Root.fromLam (factor v l)
      cases e
      have c := ((Root.arg _ q).trans (j.sub _)).trans z
      rw [send] at c
      exact .inl (applyResult path (stay _ _ _ _ _) c k)
  · simp only [inst, sub, single, undo]
    exact afterSelector inner D a b
#print axioms projection
end FrontierResearch.SecondReply
```

The output for projection lists propext and Quot.sound. This does not check the construction of the infinite marked family, the selective expansion or the descent on proofs in the preceding paragraphs.

## Evidence and next question

Independent readings covered the common-domain obstruction, its two-copy repair, the numbered induction with individual domains, the two uses of head preservation, the positive control and the four cases of the actual R argument. The distinction between the two projected types and the projection markers in the eighth test matters even though they can coincide in the uncontracted input. All results other than the indicated Lean checks are ordinary proofs. The examples in the last tests have positive R answers. They do not furnish a counterexample to historical postponement. The [printed direction](../research/claims/C001.md) is still refuted.

**Open.** The newly required deferral concerns a lambda whose bound name d is unused. It therefore does not by itself realize the [head test](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation), which requires the actual receiver to be applied either directly or through a supplied identity. The [paired binders](2026-12-14-head-test-limit.md) still preclude requiring that display inside every potential loss. Can a later application force the hidden product to appear **in the assignment being sorted**? Merely applying the value exposes a product in the function premise, which needs no sorting in R. The return must retain a new demand even with that freedom and the arbitrary earlier supplies of C089.
