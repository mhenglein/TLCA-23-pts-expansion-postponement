# A single contraction that forces another sorting

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Experiment](../experiments/route-a-closure/transition.py) · Informal. Historical EP open.

**Result.** A negative test can pass the entire remaining obligation to a strictly smaller proof, in the same system and with the same free variable. A finite term that forces this forever would refute EP. The obvious recursive generator fails. Even changing the generator at every step cannot help if each open generator has a normal form and takes its recursive calls at sort e. This exclusion concerns only the infinite path below.

## First try to break the test

In [D and R](../research/problem.md) label occurrences in a proof's **subject**. At a sort keep the axiom, at a product the rule, and at a lambda the rule forming its introduction type. Label the lambda annotation using that formation's domain proof. Leave contexts, assignments and the auxiliary codomain proof plain. Ignore trailing conversions. Contraction copies or erases these choices.

EP in a given system implies that any such R proof survives one subject step with those choices at **some reduct** of the old type. Indeed [ordinary soundness and subject reduction](../research/claims/C004.md) preserve the labels. At a root step ordinary conversion types the actual at the written domain and substitution copies its proof. Under a changed binder use ordinary context conversion. Both operations leave surviving subject rules alone. Induct on the resulting labelled D proof as in [C002](../research/claims/C002.md). At a lambda the body now has R type C below the old B. Ordinary subject reduction sorts C at the old second input. EP at this literal sort supplies that exact R premise, so reuse the rule. Other than joining the application domains and joining at conversions, the remaining rules just reuse induction. Conversely, even asking only for *some* labelled R typing after each step implies EP by forgetting labels at each step and using [C024's local criterion](../research/claims/C024.md#the-local-criterion). A term with an ordinary sort and any R typing has an R sort by [C028](../research/claims/C028.md).

Exact assignment preservation already fails for A = (λz:e.e) e and y:e. The call (λx:A.λd:e.x) y has type e→A. Its contractum has type e→e and cannot have e→A. The old target is sorted and reduces to this answer. The search below tests when a competing rule defeats an attempted exclusion.

## Make one choice unavoidable

Start with the [one-sort system](../research/claims/C015.md) or [Ω](../research/claims/C024.md) with distinguished e. Add fresh q,r and **only** r:r, (e,e,q), (r,q,e). On the one-sort base this gives exactly three sorts, two axioms and three rules. The [C054](../research/claims/C054.md) rule with first input q is unnecessary here. Both new sorts map to e, preserving every typing and reduction while fixing old syntax.

Use h:ΠT:e.T in the context. Suppose U:e, V:e, V:q in R with U ≡ V. Write K = (r→V)→e. Using fresh names form

    L = (λz:V. Πk:K. k (λd:r.z)) (h U)
    B = Πk:K. (λz:V. k (λd:r.z)) (h U)
    P = Πk:K. k (λd:r.h U).

L:e and B:e,q in R. Indeed V:q forms r→V at e, so K:e. With z:V the inner lambda has type r→V, so k returns e. Use **V:e** for the abstraction on z. The actual h U has type U. Reduce this assignment and the receiving domain to a join, leaving the result alone. L and B contract once to P. L and B are incomparable. L must contract its root to expose a product and the body then has rigid head k. B still has a lambda call there.

**Exact test.** Four statements are equivalent here.

* Some reduct of L has R sort q.
* Some reduct of P has any R type.
* Some reduct of U has R sort q.
* P itself has R sorts e and q.

A term of sort q must be a product. No axiom starts or ends at q, and [ordinary correctness for applications](../research/claims/C019.md#1-applications) excludes an application there. Thus a q-sorted reduct of L lies below P by [first-product factorization](../research/claims/C038.md). Any typing of any reduct of P gives its body a literal sort by product generation, regardless of the outer result sort. The body remains k (λd:r.h U′) with U ↠ U′. Invert application and introduction. The only rule starting at r forces an R sorting at q of the type assigned to h U′ at introduction. By variable and application inversion this type reduces from U′. The two extra variables occur in neither U nor its reducts. [Strengthen](../research/claims/C027.md#moving-a-binder-without-an-inhabitant) away d and k. Conversely, for U ↠ X with X:q in R, reduce the assignment of h U to X and introduce at r→X. Join X with V to apply k. Both formations now work on P.

**Scope.** Ask if P always has an R typing for h fresh after an old context, old U:e and V = e→I with I:e in R and U ≡ V. EP in the old system gives this. Join at e→J and use ordinary subject reduction from I and EP to sort J at e. Conversely use [C068, restricted test 2](../research/claims/C068.md#the-two-restricted-tests), where U = (λz:A.Πw:e.t) a and I → t[a/z]. A q-sorted reduct of U is below e→t[a/z]. Map the two extra sorts to e, remove h and invert the product to recover an R-typed reduct of t[a/z]. More explicitly take the C068 construction from [C029](../research/claims/C029.md). There t[a/z] is g a b[a/z] with a fresh variable g. Its reduct still has head g. Invert the last application and strengthen away g to get a typed reduct of b[a/z], exactly C029. Thus the stated test over Ω with these additions is equivalent to universal EP. Over the one-sort base it tests one-sort EP. For a negative answer **any single** failing pair suffices in its own extension. P has ordinary sort e by L → P and both historical endings there require R sort e.

## Search for an infinite path

A move from U takes its **first weak-head product**, stopping before any internal steps. Require

    U ⇝ Πk:K. k (λd:r.h Z).

Continue at Z. K is arbitrary. Keep the actual binders in scope. In particular Z need not be a product yet. An infinite path from any R-sorted U refutes EP. The first product has the original ordinary sort by [subject reduction](../research/claims/C004.md). Any R typing there would force a q-sorted reduct of Z by the inversion above. Keep the extended context throughout. Each q-sorted reduct is below the next first product. Inversion again gives a **strict subproof** of a q-sorted reduct for the following step. For this descent **do not strengthen**. Keep the proof of the codomain sort under k,d in place. Use lookup in valid contexts to avoid adding weakenings during inversion. Earlier declarations may now differ from the original ones by reduction. Compare raw open terms under the same binder names. Only the type of h is needed for the next inversion and it stays fixed. No finite proof works. No R subject reduction or bound on further reductions is assumed.

**Where recursion must enter.** Suppose Γ contains h and T has a D typing under additional parameters Yᵢ:e. Substitute terms Wᵢ of ordinary type e from Γ. If T already has a product reduct and its instance has an infinite path, then T has one with the parameters still free.

The first weak-head exposure of T commutes with substitution and remains the first product. Read its body **from the root**. Neither the whole application nor its function k can be an image since both use the fresh k. An image can contain entire matching products deeper inside, as in Πk:e.W, but this gives no move at this root. Now neither the displayed lambda nor r nor h can be a whole image of type e, by ordinary generation. The whole h Z cannot be an image either. Its type is convertible to Z, and Z exposes a product at the next step. For example h e has type e but e has no next step. Thus the pattern was present before substitution, with open argument Z₀. Invert the ordinary lambda there. Its body needs an assignment of sort q, a product convertible to Z₀. Hence Z₀ already has a product reduct. Repeat under the two binders with weakened images. The same reflection works for higher-order images if none is literally r, h, h applied to one term, or a lambda of the displayed form. This version still requires the first product to be available **before** substitution.

In particular consider a family Wᵢ:e in D with nonempty head paths Wᵢ ⇝ Gᵢ[Wⱼ/Yⱼ] substituting finitely many family members. In the same context extended by Yⱼ:e require Gᵢ:e in D. Each Gᵢ may differ. If each open Gᵢ has a normal form, no Wᵢ starts an infinite path. Follow the finite first exposure. An open head Yⱼ can only occur unapplied since Yⱼ:e. In this case continue at Wⱼ with fewer head steps left. A different rigid head could never give that first product. Otherwise the open computation must itself reach a product. Reflection would give an infinite path on that Gᵢ. A normal form cannot support one, since the product, k, lambda and h persist by confluence and each move then enters a proper subterm of the normal form.

## Replay

Run `python3.12 -B experiments/route-a-closure/transition.py` with Python 3.12.5. Set e,q,r = 0,1,2. Add any subset of the twelve rules on input pairs (r,e), (q,e), (e,r), (r,r). Try the open generator above with Z = Y and K = (r→Y)→e. A separate enumeration chooses successive outputs on (r,e), then twice on the previous result and e, ending at e.

Of 4,096 tables, 2,560 type the generator. Of these, 2,048 allow (r,e,e) and 512 more reach e via (r,e,q) and (q,e,e). Both [C018](../research/claims/C018.md) stages 0 and 1 expose an R:q product in **all** these cases. None of the 512 tables without a rule starting at (r,e) types the generator. Adding (r,e,e) lets λd:r.h Y form immediately even though Y has only e. This defeats the attempted descent.

In the base three-sort table iterate (U,V) ↦ (L,B). Full finite R enumeration checks two stages starting at ((λz:e.z)(e→e), e→e). The bounded checker finds both sorts of P through four stages. For a second seed let W be the C018 loop for Y ↦ e→Y. Its arbitrarily long product chains preclude a normal form. Wrap e→W in six identity calls at e for U. Take V = ((λz:e.e) e)→W. Both reduce to e→W but neither to the other. With two body-type nodes per lambda and 9,000 queries the blind checks of P at both stages return UNKNOWN. Directed replay starts at e→W:q and uses the preceding P:q at each later introduction. Both succeed. Two substitution implementations check the joins.

The controls also replace z:V by h U to create a demand, and apply a supplied higher-order function to expose a previously invisible product. These show why the restrictions in the reflection argument matter. The next candidate must get past this argument, for example by inspecting a higher-order recursive result before reaching the product. No infinite forced path has been found.
