# One changed argument and one missing product rule

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Search](../experiments/route-a-closure/dependency.py) · Informal. [Historical EP](../research/problem.md) remains open.

**If universal EP fails, it fails on a single argument change where both arguments have the same exact R type, both dependent calls have R-sorted assignments, and the requested target is R-sorted.** Filling just one missing unordered pair between terminal sorts restores the final expansion. Every R proof of any reduct in that enlarged system must use the added rule at the outer lambda. This locates the check without assuming that arbitrary untyped terms can be detected by a bounded search.

## First try to break preservation

Use 0:0, 0:1, 1:1 and just 000, 111 (two inputs then output). Write I(t) for λv:t.v, A = I(0) 0 and B = I(1) 0. All the following declarations and the term p w are normal.

    k : Πt:(1→1).t 0
    g : (0→0) → 0
    p : ΠW:(Πf:(0→0).0→f 0→0). g (W I(0) (k I(1)))
    w = λf:(0→0).λz:0.λx:f 0.z

The assignment of p w reduces to g (λx:A.k I(1)). The lambda has exactly the R assignments A→0 and 0→0. In fact k I(1) starts at B, which has only sort 1. A has only sort 0. Reduce B to 0 before introducing x. The assignment 0→B would be valid if we could reduce A before checking the pair. That exact answer is impossible. But 0→B itself has sort 1 and contracts to 0→0. The second historical ending works.

## Which argument changes to skip

**In any PTS**, take equally long application chains in the same context, each with some R typing. Require the heads to be mutually convertible, and likewise the arguments in each position. Choose a head and mix the arguments independently across the chains. The result has exactly the R assignment classes of the chain with that head, where classes identify convertible types. In particular the literal R sorts agree. There is no requirement that argument types normalize.

Induct on the number of arguments. Retain any assignment on the chosen chain. At the last application invert it to a product assignment on the prefix. Induction gives the mixed prefix an assignment convertible to that product. By confluence reduce it to an actual product. Its domain converts to the domain used at the supplier of the last argument. Indeed both prefixes convert. Join them in D by ordinary subject reduction, then apply [C026's comparison](../research/claims/C026.md#why-the-test-works) to the two product assignments on the common subject. Join their domains in R by reducing just the function's assigned domain and the supplied argument's assignment. Apply. Substitution gives a result convertible to the retained assignment since the last arguments convert. This proves inclusion and gives a typing of the mixed chain. Add it to the family and mix back for equality. Literal sorts are normal, so a convertible assignment reduces to the requested literal.

Thus if F L and F V are both R-typable and L ≡ V, replacing F V by F L as a product codomain under the same binder cannot lose a sort. This covers the **uncontracted** application. It says nothing about the sorts acquired after contracting its head. Changing the head can also change the answer. In the full two-sort table the bodies 0 and I(0) 0 have different sort sets. Put either under λX:0.λv:X and apply to 0 twice.

## Force the decision at one lambda

Let P have e:e and (s,e,e), (e,s,e) for every old sort s. Take the [C106](../research/claims/C106.md) declarations, writing A for its D. Arrows use fresh unused binders.

    J′ = ΠX:e.Πf:(X→e).Πx:X.f (I(X) x)       J = ΠX:e.Πf:(X→e).Πx:X.f x
    A  = J→J′              Y = J→J              i = I(J)           j = I(A) i

Take **any** P proof z:A ⊢R b:e. Denote substitution by b[v]. Put F = λz:A.e→b. All four displayed types have R sort e. A contracts to Y in one step. Reduce only the input of I(A)'s assignment to Y, so j:A. Thus j and i both have exact R type Y, F has both A→e and Y→e, and F j and F i both have R sort e. Exact substitution gives b[j]:e.

Extend P to Q with fresh 1,2,3. Add just the axioms e:1 and 1:3. Keep all old product entries. On unordered pairs with a new input use the following table, where s is old.

| Inputs | Output |
| --- | --- |
| 1,s | 3 |
| 3,s or 3,1 | 2 |
| 2,3 | absent |
| all other new pairs, including 3,3 | e |

Let Q⁺ fill {2,3} with e. The new sorts 2 and 3 are terminal (no outgoing axioms). Over ★ this gives a symmetric four-sort table with a single missing pair. In general old gaps remain.

**Projection.** Replace each fresh sort by e, fixing old syntax. This is a map on proofs and adds no axioms. For **arbitrary** Γ ⊢R m:V in Q or Q⁺, project Γ, m and V together. Induct on the derivation. Each new axiom becomes e:e and each new product rule becomes a mixed rule of P. Lookup and weakening use the mapped declarations. Products and lambdas keep both mapped premises. The map commutes with capture-free substitution by structural induction, so application gives exactly the mapped result. For type reduction, the same substitution law maps each β step to a β step. This covers fresh intermediate assignments even when m is old and V is fresh.

    h : Πp:(Y→e).Πu:Y.1→p u           M(v) = λd:1.h F v
    T = 1→1→e→b[j]                    U(v) = 1→1→F v

The context is fixed and normal. Its declaration has R sort e. For v = j or i the calls h F v have R assignment 1→F v of sort 2. To type M(j), contract F j in the assignment. The product e→b[j] has sort 3 using e:1 and b[j]:e. Form 1→(e→b[j]) by (3,3,e) and the outer product by (3,e,2). Hence M(j):T and T:2 in R. Contract j at its root to get M(i):T in ordinary D. Alternatively specialize h to Πu:Y.1→F u and use λd:1.h v. This gives a **normal target subject** λd:1.h i. Only the declaration now contains F.

**Exact test.** In Q the following are equivalent for either presentation.

1. Some reduct of M(i) has any R typing.
2. Some reduct of b[i] has an R sort in P.
3. M(i):T admits a historical ending.

For (1) ⇒ (2), inversion at the lambda requires sorting 1→(1→Z) where F i ↠ Z. In the fixed context, the body of any reduct is h F′ i with F ↠ F′. Lookup followed by the two applications gives assignments only below 1→F′ i. In the specialized context the body is h i. Reducing the declaration in the lookup assignment before applying it still gives only reducts of 1→F i. In both cases use compatibility of reduction with substitution. Since 1 has only sort 3, the inner product must have a sort other than 2. The table forces Z:3.

An application cannot have a terminal sort as its type. Pass from R to ordinary D by [soundness](../research/claims/C004.md). A last conversion to that sort would require an axiom out of it. At application, the function's product type has an ordinary sort by type correctness. Invert formation and substitute the argument into the codomain sorting. This again sorts the purported terminal sort. Weakening preserves these facts. This uses only the ordinary part of [C019](../research/claims/C019.md#1-applications).

The closed Z uses old syntax only. No old literal has axiom output 3. A lambda requires a product type. So Z is a product. Every product reduct of F i lies below e→b[i], since the root must contract and earlier internal steps are reproduced by substitution. Thus Z = e→L with b[i] ↠ L. Project its proof at 3 to a P proof at e, remove unused h,d by [strengthening](../research/claims/C027.md), invert this product and remove the unused arrow binder. This gives (2).

For (2) ⇒ (3) take b[i] ↠ L with L:s in P. The product e→L has sort 3 in Q using e:1 and (1,s,3). Reduce the body assignment and introduce at 1→1→e→L. T reduces to this type by contracting the copies of j then reducing b[i]. Use T:2. Implication (3) ⇒ (1) just drops the possible last expansion.

## Effect of filling the pair

Q⁺ always gives M(i):U(i) by the added rule. Both U(i) and T reduce to 1→1→e→b[i]. Thus T:2 supplies the final expansion. If (2) fails, every such introduction on every reduct must use the new rule at its outer product. In fact Z cannot have sort 2 or 3 even in Q⁺. Either would force a product and the same projection. All remaining sorts give 1→Z only sort 2. Exact M(i):T is then impossible even in Q⁺, since it would require F i ↠ e→b[j], giving (2) by b[j]:e.

## A closed target with only one possible sort to check

Write H for the fixed normal declaration of h. No specialization here. Take a fresh k and form

    K(v) = Πh:H.Πk:(T→e).k M(v).

We have K(j):e in Q by R. Use T:2 and (2,e,e) to sort the declaration of k, then M(j):T and two uses of (e,e,e). The single step K(j) → K(i) gives K(i):e in D. Either historical ending here needs K(i):e in R, since the requested e cannot contract.

Even **some R typing of any reduct** of K(i) implies (1). H is normal and the two product binders stay. Independently reducing T in the second declaration still leaves a variable-headed call of k on a reduct of M(i). Its R proof needs an R proof for that actual argument. Drop k by strengthening. Conversely (3) types K(i):e. If the ending uses an assignment below T, reduce just the assigned domain of k to meet it. This argument also types K(i):e in Q⁺. If (2) fails, the compulsory use of the added pair persists inside every Q⁺ proof on any reduct of K(i).

**Scope.** The universal question is equivalent to success of this test for all finite P as above. A failure directly refutes EP in Q. If EP holds in P itself, ordinary substitution at i followed by EP at the literal e gives (2). Conversely [C106's simultaneous loss](../research/claims/C106.md#a-single-development) in Ω⁺ supplies z:A ⊢R b:e with b[i] lacking every R sort on every reduct. Retain the finite proof support, e and all mixed rules with e on those sorts. A recovery in this subsystem would work in Ω⁺. The same argument for ★ makes the restricted family over that one base equivalent to ★ EP, without asserting EP for all four-sort inputs. The remaining problem is to construct such a b or rule it out.

## Checks and limits

Run `python3.12 -B experiments/route-a-closure/dependency.py` with Python 3.12.5. The four-sort test uses nine bodies, including three [C018](../research/claims/C018.md) streams and four depths of nested dependent calls. Both argument forms and both contexts recovered in all 36 tests. The [literal checker](../experiments/route-a-closure/audit.py) checked eight finite instances. Two needed the final expansion even with the pair filled. The batch limit was 18 assignments per lambda and 40,000 queries. Both tables also typed all 36 closed terms at e. These include both v choices under T and under the independently reduced declaration using 1→1→e→b[i]. The literal checker repeated 16 finite table and term combinations. This does not assume the changed declaration stays sorted for arbitrary b.

As a negative control replace F by λz:A.W with W the C018 stream for X ↦ X. Its successive weak-head runs take 6+2n steps to the next call, by expanding the [definition](../experiments/route-a-closure/loops.py). There is never a product by head standardization. The script checks the first four transitions. A cap of four reports UNKNOWN in Q. In fact even D cannot type the lambda in Q. Join any proposed body assignment with 1→F i by confluence and preserve its ordinary product sorting by subject reduction. The same table forces an ordinary sort 3 below F i, hence an impossible product. The control violates the input requirement on F.

A separate search uses h:Πf:(d→r).Πv:d.f v, subject λu:a.h F L, and target a→Z, with Z either F V or its root contractum. Require h valid, F:d→r, L:d and the target sorted in R. Paths from L,V to a common term certify ordinary conversion. Try reducing F L along the displayed path until the product forms, then join with the target. Independently test every witnessed target sort at the common product after firing F. D preserves that exact sort, so a certified R loss there alone would refute EP.

* All 4,096 two-sort tables, 1,024 [cyclic samples](../experiments/route-a-closure/hunt.py) each at sizes three and four, and the [256 tables](../experiments/route-a-closure/completion.py) around {2,3}. Loop runs require 0:0 and 000. Seeds 230139 and 230140. The [batch checker](../experiments/route-a-closure/checker.py) uses 10 assignments per lambda and 50,000 queries per family.
* Of 3,464,394 trials after the declaration and function checks, 958,611 had ordinary certificates. All recovered. The argument result excludes all 361,581 cases with Z = F V before contraction. The 944 blocked initial products all used an exposed target. The longest displayed repair took eight steps. All 7,339,963 witnessed target sorts survived at the join, including tests without a valid L:d. Counts include overlapping trials. No queried recovery was left undecided.
* Across the two-sort tables, 4,352 pairs of typed two-argument calls gave 26,112 other choices of head and arguments. Full finite assignment sets modulo conversion agreed for each fixed head. In 560 pairs they differed between heads.
* Full finite assignment sets on 110 selected two-sort inputs confirmed 70 cases requiring expansion. The literal closure limit is 5,000. Neither a cutoff nor the absence of a counterexample in these families decides EP.
