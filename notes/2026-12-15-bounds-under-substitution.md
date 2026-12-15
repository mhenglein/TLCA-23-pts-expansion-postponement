# Uniform parallel bounds under substitution

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7722297187) · [Problem](../research/problem.md)

**Result.** In [the eighth test](#eighth-test-an-unconditional-obstruction-with-no-substitution-left) failure of historical EP in any table forces a sorted application whose whole R proof passes every single parallel step in every valid reduced context, while a later development permanently loses the chosen sort in one such context. At some still sorted stage every proof must use more nested lambda formation premises. [The fifth test](#fifth-test-charge-the-type-before-supplying-the-variables) also gives a sufficient transport calculation for one parallel step under arbitrary supplies meeting explicit bounds. Historical EP is open.

## Plan before investigation

The [two-branch calculation](2026-12-15-delayed-codomain-comparisons.md#sixth-test-which-steps-must-disappear-simultaneously) requires unbounded rounds in the outer computation and one application per visible wrapper, with bounded rounds in all other internal positions. A fixed ordinary proof has only finitely many comparisons, and each path of parallel reductions survives arbitrary simultaneous substitution with no increase in its length. Try to pass this bound through the comparisons used in actual applications. Test product projection, substitution and sorting separately. Try to recover an R response through genuinely dependent codomains without any bound on local context length. Compare [C007](../research/claims/C007.md), [C117](../research/claims/C117.md) and the [paired binders](2026-12-14-head-test-limit.md). Stop within eight unsuccessful tests.

## First test. Measure the two directions separately

Use raw syntax. Write T⁽ⁱ⁾ for i complete developments including annotations, ↠ for compatible beta reduction in zero or more steps and ⇒ for one parallel step. Put

    δ(T,U) = min { i ≥ 0 | U ↠ T⁽ⁱ⁾ }

with infinity if the set is empty. The expression on the **left** pays for the requested developments. In particular δ(T,U) = 0 just when U ↠ T. Finiteness is exactly convertibility by confluence and [cofinality](../research/claims/C007.md). A finite witnessing bound i remains a bound at any larger number. The reverse bound can differ arbitrarily. For example the Aₙ of C007 reduce to ★, with δ(Aₙ,★) = n.

This is a directed distance with the triangle inequality. Given U ↠ T⁽ⁱ⁾ and V ↠ U⁽ʲ⁾ use monotonicity of development to obtain V ↠ T⁽ⁱ⁺ʲ⁾. In particular reducing T can only decrease the distance with U fixed. Arbitrary contexts of terms taking several inputs cost the maximum of the bounds on corresponding inputs. Indeed if every Uᵢ reaches the k-th development of Tᵢ then the context applied to Uᵢ reduces to that same context on the developed inputs. Simultaneously doing k parallel steps on the inputs inside the context puts this last expression above the k-th development of the whole target by the triangle law. No step at the enclosing nodes is necessary to get there.

**Simultaneous change.** Suppose δ(T,U) ≤ k and for every variable x also δ(σx,τx) ≤ k. Then

    δ(Tσ,Uτ) ≤ k .

Reduce Uτ to T⁽ᵏ⁾[σ⁽ᵏ⁾], using the reductions of τ only where needed. This expression results from k parallel steps of Tσ by parallel substitution, with the same bound regardless of duplication. Hence it reduces to (Tσ)⁽ᵏ⁾. The case of empty syntax or unused variables imposes no additional conditions.

In particular for each conversion in a finite derivation one can choose a single bound for both directions before every substitution of the same actuals. Even different actuals are allowed at that bound if the two lists already agree in both directions to it.

## Second test. Projecting a product costs nothing

Suppose T and U are convertible and have weak-head products Πx:A.B and Πx:C.E, respectively. If δ(T,U) ≤ k then

    δ(A,C) ≤ k      and      δ(B,E) ≤ k .

Indeed U ↠ T⁽ᵏ⁾ ↠ (Πx:A.B)⁽ᵏ⁾ by monotonicity. This last product has fields A⁽ᵏ⁾ and B⁽ᵏ⁾. By [head factorization](../research/claims/C038.md#1-the-descent-test) the first product of U reduces to this very product. Project its fields. In particular only one of the head products needs to be known in advance, as convertibility gives the other by confluence and standardization. Head delays themselves can be arbitrarily long.

Pass to the result field and supply arguments a,d with δ(a,d) ≤ k. The first test yields δ(B[a/x],E[d/x]) ≤ k. This repeats along arbitrary finite paths, with no increase. The path can use either field, keeping binders in scope, and supply arbitrary simultaneous substitutions respecting the bound. Renamings are included. Where both directions are controlled the argument is symmetric. This is stronger than adding all intermediate comparison distances when two runs use the corresponding actual inputs. It does not allow introducing unrelated conversions at each step without cost.

The same calculation compares the two annotations in a direct or wrapped [display](2026-12-14-head-provenance.md) to any corresponding assignment already available at finite distance. For example two ordinary assignments of one supplied literal identity both compare to its annotation after passing to the first domain, with at most the original distance to its written arrow. It is necessary to supply a bound for the comparison to that arrow in the first place.

## Third test. A budget on a whole R derivation

Fix an R derivation and a simultaneous substitution σ into an R-valid target, each image having an R assignment convertible to its specialized declaration. At a variable with specialized declaration T and actual assignment U choose any finite budget k ≥ δ(T,U). Lift the substitution under binders by the fresh variable when its new declaration has been sorted. That new variable costs zero. A budget k at m:T certifies an R assignment U of mσ in the actual context satisfying

    U ↠ (Tσ)⁽ᵏ⁾ .

The assigned subject is **unchanged** after specialization. Keep the actual U rather than immediately reducing its assignment. Use these rules.

* At lookup use the given assignment. At an axiom or product use budget zero, after passing the necessary side premises. At literal sorts every successful budget gives the precise sort. Weakening transports the old response. At an assignment reduction keep the budget by monotonicity.
* At application retain only the function budget. Indeed its assignment reaches the development of the requested product. Expose the first product of that assignment. Its fields reach the respective developments by the second test. Join the domain with the actual argument assignment, which need only be convertible. Keep the exposed codomain unchanged while using this join. After applying, the second test gives the required bound at the result, regardless of the argument budget.
* At λx:A.b with body type B use the domain and codomain sorting proofs from the given R introduction, also specialized by the rules here. Thus the new domain is sorted and Bσ has its literal R sort q in the extension (using lifted σ). For body assignment U with budget k, choose a reduct W of U with the required sorting in that extension. In particular W:q suffices using the original rule. More generally any sort compatible with a new domain sorting and some product rule suffices. Return Πx:Aσ.W. Any l with W ↠ (Bσ)⁽ˡ⁾ is a sufficient new budget, as the domain can develop too. Such an l exists by conversion and cofinality.

These rules are an induction on the proof, using the formation components of a product by inversion. One can carry these components through weakening. For a product assigned a sort, a final R assignment reduction can change neither that sort nor the written product. In particular the only extra search concerns W. The theorem allows any number of local variables and actual applications. It uses the original rule at a product, and the last clause uses an R sorting of W itself.

**No increase.** At a lambda first try to retain k. This is possible whenever (Bσ)⁽ᵏ⁾ admits a compatible R sorting. It also suffices to have an R-sorted intermediate W with U ↠ W ↠ (Bσ)⁽ᵏ⁾. Thus, if all these tests succeed, budgets can be bounded by the maximum of the initial lookup budgets. It is not necessary to add the delays of successive applications or pay for unrelated argument computations.

**Where a true failure leads.** If the specialized conclusion has no R assignment in the required conversion class, run the proof, allowing **all** finite increases at lambdas. At the first impossible choice the specialized B already has an R sort q and U has no reduct with any compatible R sort. In particular no reduct of (Bσ)⁽ᵏ⁾ has such a sort. If a smaller premise fails, take its first impossible choice instead. All reached target contexts are R-valid. The resulting k is positive, since k = 0 would admit Bσ itself. This distinction matters. A failed test at just one proposed W or even at the complete development is insufficient to conclude permanent loss.

## Fourth test. The fixed change

In the [C106 declaration test](../research/claims/C106.md) the only positive initial cost is 1, as the unique redex of J′ contracts to J. The same holds under substitution of the closed identity for h:D. Therefore at a failure even of the no-increase procedure there is a lambda whose specialized codomain is R-sorted at q, whose first complete development has **no** compatible R sorting, and whose body has an assignment reducing to that development. At all completed earlier lambda checks no increase was needed. This combines the body assignment with the sorting in the same actual context. There is no conclusion here that this first development is lost under further reductions.

In the other direction, if for each eligible proof every successfully specialized lambda codomain with its prescribed R sorting also has a compatible R sorting of its first development, the fixed test succeeds, hence historical EP follows in the scope of C106. As a proposed proof of EP this has a serious limitation. If EP holds then ordinary subject reduction followed by EP already sorts every such development at q. Moreover C106 exhibits a reduction from arbitrary failure to an instance where a later sort is genuinely unavailable. Thus allowing arbitrary delays only in the *applications* does not solve the problem.

## Fifth test. Charge the type before supplying the variables

A different bound avoids one whole class of new redexes. We now change the subject by **any single parallel step**, including arbitrary contractions of applied lambdas, in addition to supplying parameters. In contrast with the third test, keep the budget in the source:

    m ⇒ n,   Γ ⊢R m:T,   goal Δ ⊢R nσ:T⁽ᵏ⁾σ .

Here T⁽ᵏ⁾σ develops first and substitutes afterwards. It can be strictly earlier than (Tσ)⁽ᵏ⁾. The statement is conditional on a finite calculation in the proof below. It does not require the terms in the images of σ to be normal, closed, or unchanged from one declaration to another. Require Δ R-valid and for each variable x a budget j ≥ 1 and an R typing of σx at the substituted j-th development of its declaration, with the usual weakenings. These data also give a D-typed substitution by ordinary validity, substitution and conversion in declaration order. We always use positive budgets in this test. A result at k can be increased arbitrarily by assignment reduction.

Carry out the following calculation on the given proof with the requested parallel step. Use generation through weakening and assignment reductions at a product formation and at a literal lambda used as a function. Equivalently derive those components in place by induction on the proof with the final weakening propagated to the components. Inverting a lambda assigned Πx:D.E yields its written domain L and body typing b:B with L ↠ D and B ↠ E. Its accompanying product formation supplies the component sortings in the source.

* At lookup use the given budget. At axioms return 1. Weakening restricts the substitution. At an assignment reduction T ↠ S retain the budget k, or choose any positive j with T⁽ᵏ⁾ ↠ S⁽ʲ⁾. Monotonicity permits k itself.
* At a product with requested new domain A′ and codomain B′, recurse at the indicated domain reduction. Its literal sort is exact. Add the actual declaration x:A′σ. For this variable the budget is 1, since A′ ↠ A⁺. Recurse at the indicated body reduction. Both literal sorts are exact, so form the product and return 1.
* At an application retaining the root relabel the argument by the requested a ⇒ a′. Recurse on both premises. With function budget k at the original assignment Πx:D.E, the new function has assigned domain D⁽ᵏ⁾σ and codomain E⁽ᵏ⁾ under the lifted substitution. The new argument has an assignment convertible to this domain. Join only the domain and apply. Before σ the resulting assignment has shape E⁽ᵏ⁾[a′/x]. This reduces to (E[a/x])⁽ᵏ⁾ by a k-round substitution, using a ⇒ a′ and padding. Thus return k, or any positive j with

      E⁽ᵏ⁾[a′/x] ↠ (E[a/x])⁽ʲ⁾ .

* At an application contracting the root, the request gives b ⇒ b′ and a ⇒ a′ and asks for b′[a′/x]. Recurse on the argument at assignment D, obtaining budget k. Give x the actual a′σ and **any** positive j with

      D⁽ᵏ⁾ ↠ L⁽ʲ⁾ .

  There is always such a j, at most k + δ(L,D) if one chooses the least. Recurse on the original body proof at b ⇒ b′ with this extended substitution into the **same** Δ. With body budget l the resulting assignment before the outer σ is B⁽ˡ⁾[a′/x]. Return l or any positive i with

      B⁽ˡ⁾[a′/x] ↠ (E[a/x])⁽ⁱ⁾ .

  Indeed monotonicity for B ↠ E and parallel substitution permit l. No contraction created by plugging a′σ into b′ has been requested. The proof need not retype the body with an independently reduced declaration for x.
* At a lambda retained by the requested step, with annotation A ⇒ A′, specialize the formation proof of the domain at that step. Recurse at b ⇒ b′ as for a product with the new variable at budget 1. Given the returned body budget k at B, the additional test is

      B⁽ᵏ⁾ ↠ B⁺ .

  If it passes, use the smaller original codomain formation proof at the parallel request B ⇒ B⁺ **before** substitution, under the same new variable. This gives exactly the needed R sorting. Reduce the body assignment to B⁺σ and introduce at Πx:A′σ.B⁺σ, then reduce just the domain to A⁺σ and return 1. Neither a sort for a redex newly created by the simultaneous substitution nor an R subject reduction theorem has been assumed.

These calculations prove the asserted implication by structural induction. In using generation one can first strip the last assignment reductions and weakenings and select the actual ancestor premises. The induction parameter is their original proof height, with any already stripped weakenings treated by renaming the permitted images. For a product formation used in introduction the two sort premises can also be retained as induction conclusions through weakening. No call is made on the expanded proof produced by substitution. The positive calculations use finitely many exhibited reduction paths, including any optional budget decreases. Failure to find a path by bounded search is inconclusive.

## Sixth test. How large can a required budget become?

Take the fifth test with initial budgets at most K ≥ 1. At each contraction put μ(L,D) = δ(L⁺,D⁺) and **choose** j = k + μ(L,D), with k the argument budget, or take the least allowed positive j. Indeed D⁺ ↠ L⁽¹⁺μ⁾, and applying k−1 developments proves the required comparison. Monotonicity gives μ ≤ δ(L,D). Use the unconditional bounds elsewhere. Every successful result has budget at most

    K + Σ μ(L,D)

where the sum counts **occurrences in the original proof** of applications with a literal lambda as function, L its written annotation and D the assigned domain. In particular no term copied by a later substitution is counted again. To see this, at a contraction use the subtotal in the argument, add the cost of the site and then use the subtotal in the original body premise. The latter and the argument premise are disjoint in the proof tree. In retaining a lambda, even if component premises are visited separately each new invocation starts with the same inherited budgets and budget 1 on the new variable. The results of different component checks never add together. All other rules take one budget or reset it. This also bounds the first unsuccessful **body** budget and each local recursive call by the displayed global expression.

If K = 1, a first unsuccessful body check needs a preceding contraction with D⁺ not reducing to L⁺. Indeed otherwise the specified choice is 1 at each contracted site, as in [C007](../research/claims/C007.md). More precisely trace the budget greater than one backwards from the body. Retained applications use only the function, and weakening and assignment reduction cannot increase the budget. A retained introduction or a formation would reset to one. At a contracted call follow its body until a supplied variable is used. This variable carries the cost of the supplied argument and of the contraction. At such a cost either there was a failure of the unit test on an input of budget one, or the argument already cost more than one and the trace continues there. An unused supplied variable cannot contribute its cost. There are no cycles in this accounting.

The convention on j is important. Review caught the error in allowing the larger k + δ(L,D) indiscriminately in this argument. In ★ take L = A₂ → A₁ and D = A₂ → ★. With a:D consider λw:★.(λx:L.x) a, reducing the applied function domain alone to D. Here D⁺ = L⁺ and the unit choice works, but δ(L,D) = 1. From unit input an unnecessary charge of 1 would give body budget 2 and the false requirement L⁽²⁾ ↠ L⁺. This is the reason for using μ.

A useful further option at a retained lambda is a different check. If B⁽ᵏ⁾ has a **lambda-free** reduct H, the check always succeeds, even when returning to B⁺ is impossible. By ordinary subject reduction H has the prescribed ordinary sort. Under any D-typed substitution into an R-valid context with actuals R-typed at convertible assignments, a lambda-free ordinary judgment gives an R assignment convertible to the required one. Induct on the ordinary proof, using the exact literal sort results at formation, joining only the domains at application and lifting by a fresh variable at a product. Conversion only composes convertibility. There can be no introduction at a lambda-free subject. Thus Hσ has the required R sort. Introduce using Hσ and take budget l ≥ k with H ↠ B⁽ˡ⁾. This option need not obey the previous sum. If H is already B⁽ᵏ⁾ take l = k. In particular this repairs the arbitrarily large delays of C007 at their actual budgets.

## Seventh test. An application where the expensive variable survives

Work in ★. Take Aₙ as in C007 with n ≥ 2. In the context

    Z:★,   h:ΠX:★.X → Z

use

    m = λd:★.(λx:Aₙ.h x) ★ .

Under x:Aₙ reduce its assignment to ★. Then h x has type x → Z, sorted at ★. Introduce and reduce the applied function's assigned domain from Aₙ to ★, keeping its codomain. Thus m has R assignment Πd:★.★ → Z. There is a literal redex whose assigned domain ★ does not reduce to the developed annotation Aₙ₋₁. The C007 alignment test fails there.

Contract that redex. The supplied x gets budget n. It is used in the argument of h, including in the **resulting type**. However h has budget 1 and so does h x. The final body check at ★ → Z is immediate. This works even with an actual substitution sending Z to the closed [C018 type T₀](../research/claims/C018.md) and h to a variable declared at ΠX:★.X → T₀. These images meet the unit requirements as the source declarations are normal. The resulting assignment Πd:★.★ → T₀ has no normal form. No development of T₀ was required.

For comparison replace h x by x and keep Aₙ as the written codomain of the applied identity, exactly as in C007. Without the extra option the body check stops. Its budget n needs ★ to reduce to Aₙ₋₁, which is impossible. With the extra option the sorting of ★ suffices. Thus even arbitrarily large failure of the numerical return test alone does not give a lost sort.

## Eighth test. An unconditional obstruction with no substitution left

One can get a stronger **necessary** statement by discarding the numerical return test, keeping the distinction between one requested step and a later sorting, and arranging to substitute a contracted argument **last**. This removes the possible new redexes between a proof and supplied syntax from the final obstruction.

### Statement

In each fixed pure type system, historical EP fails if and only if some R sorting Γ ⊢ T:s has both properties below.

1. For **every** R-valid pointwise reduct Δ of Γ, and **every** parallel step T ⇒ V, we have Δ ⊢R V:s. In particular T itself and T⁺ keep s in every such Δ.
2. In **one** such Δ there is an integer k ≥ 2 for which no reduct of T⁽ᵏ⁾ has R sort s.

Moreover one can require the first property at **every premise** of a chosen proof tree for T:s, with an assignment reducing from the original one instead of exactness for nonsort assignments. The target context ranges afresh at each premise. A proof of Γ ⊢R T:s can be chosen strictly shorter in height than every proof of a certain later still sorted stage in Δ, as specified below. There is no bound on context lengths, number of rules or size of the terms. The negative clause concerns a **prescribed sort**. In a nonfunctional table it need not exclude other sorts.

### Proof

Use R proof trees on already R-valid contexts with lookup and axiom directly available there. Keep both formation premises explicit at product and introduction, using the same product rule at the latter. More precisely introduction uses the domain sorting, the codomain sorting in the extension and the body typing at that codomain. Keep application and assignment reduction. The height is the usual tree height in this presentation, not counting separate witnesses of context validity. This is equivalent to R by weakening, validity and inversion. In particular at a sorted literal product the two formation premises can be recovered through a trailing assignment reduction since the initial assignment was already a sort.

Say that a proof of m:A passes if in every R-valid context Δ obtained by reducing each declaration in place, each m ⇒ n has an R typing n:U there with A ↠ U. These tests retain all names. By [C006](../research/claims/C006.md), failure of historical EP gives a nonpassing proof, even allowing unchanged context. Indeed C006 even permits further reduction of n before answering. Take the least height h of any nonpassing proof in this table, and fix a failure at a context Δ and a parallel step of its subject.

Lookup passes by the new declaration and an axiom is unchanged. A trailing assignment reduction passes by joining its conclusion with the returned assignment from the smaller proof. At a product, first pass the domain premise, then extend by the obtained domain, which is sorted at the original sort. Pass the codomain premise there. This extension is a pointwise reduct of the old one. At an application retaining its root, pass both smaller proofs. The new function assignment is a reduct of the old product and has a domain joinable with the new argument assignment. Apply at the join. Its result is below the old result by compatibility of reduction with substitution.

This leaves two cases.

* **Retained lambda.** Write the step λx:A.b ⇒ λx:A′.b′. The old body type is B with B:q. Pass the domain sorting at A′ and extend Δ by x:A′. Pass the body proof at b′ there, obtaining an R assignment U with B ↠ U. No reduct of U has R sort q there. Any such reduct would allow assignment reduction and introduction at a reduct of the original product. The same exclusion holds for every sort compatible with any available R sorting of A′ and some product rule. Take T = B, s = q, with source and target contexts extended by x:A and x:A′. Its given proof has height less than h. With k = δ(B,U), every reduct of T⁽ᵏ⁾ is below U.
* **Contracted application.** Use L,D,B,E as in the fifth test, with b ⇒ b′ and a ⇒ a′. Pass the argument premise to get Δ ⊢R a′:V for D ↠ V. Hence L ↠ V. No reduct of V can have **any** R sort in Δ. If W such a reduct were sorted, extend Δ by x:W. This pointwise reduct of the original body context permits passing the smaller body proof at b′. Its returned assignment and E reduce from B. Join them and reduce the assignment to the join. Now give a′ type W by R reduction and substitute it exactly. The resulting assignment reduces from E[a/x] since a ↠ a′. This would answer the selected step, contradiction. Take T = L at the sort supplied by its original formation and k = δ(L,V). That formation is strictly below the failed proof even if the lambda was given the applied product by trailing assignment reductions.

In both cases a proof of T:s of height less than h is available. It and all its premises pass. In particular the selected Δ admits T⁺:s and T:s. Thus k cannot be 0 or 1. This proves both properties. Conversely an ordinary context change and ordinary subject reduction give the original sort s at T⁽ᵏ⁾ in Δ. Historical EP there would yield exactly that R sorting, impossible. This direction uses the [historical orientation](../research/problem.md) at the literal sort.

### Where proof height must increase

In that same Δ, let j be the first index where T⁽ʲ⁾ lacks R sort s. It exists with 2 ≤ j ≤ k. Every R proof of T⁽ʲ⁻¹⁾:s in Δ has height at least h, since it fails at the next complete development with no context change. This gives the announced height increase even if some other sort is available or s later returns. Permanent loss at k was proved separately. The argument gives no growth rate and the heights of intermediate proofs need not increase monotonically.

### An application suffices

Independent review pointed out a further reduction. The T above can be required to be an **application**, preserving the same k, pass properties and height comparison for the resulting witness. If T is a product, recover its original formation and prescribed input sorts. If the k-th development of its domain has no reduct with its prescribed R sort in Δ, take that domain and its subproof. Otherwise extend Δ by a reduct with that sort. No reduct of the k-th development of the codomain at the prescribed second input sort is possible there, since otherwise we could form a reduct of the k-th development of the product at its original sort. Thus take that codomain in the original extension and compare it to this new target extension. Each choice uses a subproof of height below h. This is the [C003 descent](../research/claims/C003.md) with a fixed budget. A variable or sort cannot be the endpoint since it is unchanged and passes. A lambda cannot have a literal sort in R. Recompute j for the selected application.

If only properties 1 and 2 matter, one can take the initial context to be Δ as well. The identity parallel step gives Δ ⊢R T:s and every pointwise reduct of Δ is a pointwise reduct of the original source. This need not retain the small proof or its guarantee at all premises.

### Counting just the formation premises of lambdas

There is also a version where the forced increase ignores ordinary proof height. Give an R proof a number r. Count one for each passage **from a lambda introduction to either of its formation premises** on a proof path. Count zero for entering its body proof or following any other edge. Take the maximum over paths. The convention on context validity is unchanged. This differs from the [C020 trace](../research/claims/C020.md), which chooses one fixed branch, and the [independent identity audit](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/1432a7a0f0f4dee281800d14af2d2650ce90c08b/notes/overnight-identity-r2.md#2-charge-only-a-return-to-a-stored-type), which tests cycles in one decoration.

Minimize the pair (r,height) lexicographically on nonpassing proofs. All proper premises still pass. In the two places where the argument selects the sorting T:s, it crosses a counted edge, going to B at the retained lambda or L at the applied lambda. Thus the selected sorting has r strictly less than the minimal first coordinate. Subsequent product descent cannot raise r. At the first index j losing the sort, every proof at j−1 fails the single-step test, so has r at least that minimal coordinate. This proves a strict increase in the minimum required number of visits, from the selected source proof to any proof at j−1 in the target context. The witness in this minimization may differ from the one for plain height.

An increase by itself is possible even with exact successful substitution. In ★ use

    P = Πf:((★ → ★) → ★). f (λu:★.u)
    a = (λX:★.λh:X.h) P

and k:(P → P) → ★. The term k a has sort ★ with r = 1. The proof of P uses the displayed identity with lambda-free formation premises. The outer lambda binding X has a formation proof using only sorts, variables and products. Its body has r = 1. But in the reduct k (λh:P.h) every proof must enter the sorting of P from that lambda, and this sorting uses the lambda on u, forcing r ≥ 2. Both subjects are R-sorted. This falsifies a nonincrease argument based only on the number of formation visits. The crucial additional requirement above is actual permanent failure later.

## Outcome

**Historical EP remains open.** The original printed display is separate. The numerical tests do not resolve the [head experiment](2026-12-15-delayed-codomain-comparisons.md). Bounds for each fixed conversion survive all matching applications, but this does not bound a sequence of different conversions arising as calls are contracted. In particular the arguments above do not obtain a successful two-branch input from a general failure, as warned by the [paired control](2026-12-14-head-test-limit.md).

The arguments are informal. One independent reading checked the simultaneous replay and corrected the budget choice in the sixth test. Another checked both branches of the minimal-height argument and suggested the application descent and the alternative initial context. The last weighted version and its control are ordinary arguments. No kernel verification of the new results is claimed.

This stops the attempt to control all demands by the original application distances. The next question is whether one can control **which** increase in visits is relevant after substitution. In the control it is just the insertion of an already available argument proof into a lambda annotation. Can a first permanent failure require a new sorting dependency that cannot be discharged by retaining such a proof?
