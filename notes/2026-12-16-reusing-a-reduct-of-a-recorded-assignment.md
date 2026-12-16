# Reusing a reduct of the recorded assignment

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7754479161) · [Refinement](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7754822824) · [Problem](../research/problem.md)

## Plan

The [open calculation](2026-12-15-sorting-a-return-before-its-arguments.md) can lose its assignment after a substitution. At a surviving lambda try sorting **below the particular assignment returned by the body proof**, using a reduct of the original open sorting. Charge the resulting recursive calls to the applications needed to supply the arguments. Use the [finite stock](2026-12-15-applicative-generators.md) so that this tests every ordinary proof. Check changed arguments, nonfunctional rules, shared suppliers and the two-binder control. Try to remove any remaining duplication by separating the two calls. Pivot within eight unsuccessful tests. All new mathematics here is informal.

## First test. What a cofinal reply buys

Use ordinary D, reduction-only R and unbounded R-valid contexts Γ. Write H(m,T) for

    for each m ↠ n there exist n ↠ u and T ↠ V with Γ ⊢R u : V .

Here ↠ is compatible beta reduction. H is invariant under conversion of the subject and independently of the assignment by confluence and R reduction on assignments. Ordinary legality at the desired pair must be checked separately. No R subject reduction is assumed. Use [C081](../research/claims/C081.md) for the following equivalence in each specification.

* Historical EP implies H at every ordinary pair in such contexts, by ordinary subject reduction.
* A failure gives a member of the specific trap M in C081 with its entire cone in M. The context is R-valid and the ordinary sorting at its literal sort has no R reply even after reduction. Thus it suffices to have H for all these ordinary pairs.

The [Seven test](../research/claims/C089.md) is consistent with this use. At a normal instance there is no subject freedom, and at a literal sort there is no assignment freedom either. We have not restricted the length of any local telescope.

Suppose the ordinary introduction uses A:p, b:B and B:q in the appropriate scopes and the rule (p,q,s). It suffices that H(A,p) and that in **every** extension by x:A′ with A ↠ A′ and Γ ⊢R A′:p, we have H(b,B) and H(B,q). Given a requested reduction of the lambda, recover a further domain A′ at p first. Then recover the requested body below its reduction, say b′:U with B ↠ U. **Request U itself** in H(B,q), obtaining U ↠ V and V:q in R. Reduce the body assignment to V, form and introduce. Products use the same argument without the body-typing step. The ordinary data transport by ordinary context conversion to the chosen extensions. This uses neither unique sorts nor a fixed principal product. The [erasable loop](2026-12-15-sorting-the-principal-assignment.md) need not be followed at all.

The application rule works immediately if the operator cannot reduce to a lambda. Repair both parts of the requested reduct, join the inferred domain with the argument assignment and apply. In detail the inferred function assignment reduces from the prescribed product, so has product shape, and the resulting assignment reduces from the specified result by substitution compatibility. Even if prescriptions are only convertible, first use the H invariance at a specified product and domain. In particular this works for any legal spine headed by a variable with H operands, regardless of dependence.

There is also a rule when the **operand** cannot reduce to a lambda. Assume ordinary legality and H(f,Πx:A.B), H(a,A) with that restriction on a. The conclusion is H(f a,B[a/x]). If f can reach λx:L.b then L ≡ A by generation. By H invariance work at b[a/x]. Every reduction requested there factors up to further reduction into one in b and one in a. Indeed label each inserted a as a box. No beta step can contract a box against an outside operand, including after duplication or reduction in the box. Project outside moves by putting x back and join the finitely many residual contents. Take an R reply a′:W at the resulting argument request with A ↠ W. Join W with L and request the lambda with this annotation and the projected body reduct. Invert its R reply. Its domain K reduces from W, and its body assignment reduces to a reduct of B by projection. Assign a′ exactly K and use R substitution, then reduce the result assignment as needed. This is the noncrossing case of the [marker argument](2026-12-14-cofinal-families.md#supplying-the-two-sides). In particular a last actual at e cannot cause the first H failure.

### Why the number of requested contractions alone is insufficient

Take axioms 0:0, 0:1, 1:3, 2:3, 3:3, e:e, all the mixed rules (p,e,e),(e,p,e), and just (0,0,0),(3,1,3) besides. Put

    Y₀ = 0                 Yₙ₊₁ = (λz:0.Yₙ) 0
    g : Πy:2.e → Yₙ        V = K 2 1 0 .

Here K is the stock constant below. Use L for (3,1,3). The context is R-valid, using Yₙ:0. The second parameter V has type Πy:2.e → 1 using 0:1. The third g is legal by ordinary conversion since V y e and Yₙ both reduce to 0. The three contractions of L 2 V g leave the normal λy:2.g y e. Every R introduction there must use the terminal assignment 0. Indeed the application can only return a reduct of Yₙ, and each positive Yⱼ has only R sort 0, since a body assignment 1 would need (0,3,_) at introduction. The domain 2 has just sort 3, with (3,0,_) missing. All reducts of Yₙ are Yⱼ, and getting to 0 takes n steps, possibly already inside the assigned product. The final choice is possible by 0:1. Thus an arbitrarily long hidden comparison can be necessary even with a fixed visible request. This control has an R solution.

## Second test. A uniform source of recorded assignments

Use a finite specification with an axiom out of every sort, e:e and all the mixed rules above. By [finite support and the two fresh sorts](2026-12-15-applicative-generators.md#first-test-allow-an-input-for-every-sort) this suffices for the universal problem. In that reduction the fresh h for old top sorts matters. Merely adding s:e at each top sort would break reflection at introductions. The present analysis also applies to ★ by itself.

Use the stock of [tests three and four](2026-12-15-applicative-generators.md#third-test-five-templates). An applicative tree is a variable, a designated stock leaf (including its chosen typing as part of the label), or an application of two such trees. Use ordinary conversion freely on assignments and ordinary application with the indicated convertible product and domain. Take **no** extra data at an application. Compare assignments only in the conversion class thus determined by the labelled tree in its context. Indeed lookup and labels determine their classes, and product injectivity and substitution determine the class at application. This is local to the tree and uses no uniqueness theorem for D.

Every ordinary typed term has such a tree reducing to it at the same ordinary type, by the [translation](2026-12-15-applicative-generators.md#sixth-test-translate-every-ordinary-term) followed by forgetting the additional data. Therefore a failure is equivalent to some failure of H on these trees in an R-valid Γ. Every tree has an immediate R answer below its prescribed type, by joining at applications. This fact alone does not handle a request to open a leaf supplied with arguments.

Here are the only nontrivial heads. Write ⟦A⟧B for Πx:A.e → B, allowing B to use x and changing the name as appropriate. Arrows use a fresh unused binder. Type parameters p,q,r,s stand for sorts. Abbreviate the leading typed binders by the parameter names.

    I A x d       = x
    K A B b x d   = b
    P C V         = Πy:C.V y e
    L C V b y     = b y e
    S A c v f g x d = f x e (g x e) .

These are equations by contracting the displayed initial arguments of closed lambdas. The last d, when present, has domain e. I and K use A:p, B:q, b:B, x:A. For P,L use C:q, V:⟦C⟧r, b:⟦C⟧(V y e), y:C and rule (q,r,s). For S use that same rule and

    A:p, c:⟦A⟧(e → q), v:⟦A⟧(Πy:Cₓ.e → r),
    f:⟦A⟧(Πy:Cₓ.Dₓ(y)), g:⟦A⟧Cₓ, x:A,
    Cₓ = c x e e,  Dₓ(y) = v x e y e .

The recorded return after x,d is Dₓ(g x e) at sort r. When x has been supplied, write a for its actual value. None of c,v,f,g has to be normal or to ignore x. The auxiliary heads project a domain or the product remainder of one of the above telescopes after an initial prefix, with a dummy d:e before the projected expression. Recursion on smaller prefixes also makes projections of those projections. There are also leaves for their assigned types, and sorts with their axioms.

In the following calculations, a residual tree after applying a head keeps the labels of its operands. Its ordinary typing at the indicated class follows directly by specializing the displayed variable applications at those operands. More explicitly, peel the outer conversions, use product injectivity to transport the next argument to the prescribed domain by ordinary conversion, and use ordinary substitution in the remaining telescope. Each needed conversion target is sorted by the original formation proof after the earlier substitutions. Reattach trailing arguments by ordinary conversion, using compatibility of substitution. When remaining binders are repaired instead, transport the ordinary tree data by weakening and ordinary context conversion. This also works for each auxiliary projection with its own designated telescope.

## Third test. Count occurrences of S

Write σ(t) for the number of leaves labelled as the **function S itself**, summing over all its instances. A type leaf or an auxiliary projection derived from S is not one. Minimize, over H failures in the fixed table and all R-valid contexts, in this order.

1. σ(t).
2. The total number of leaves other than variables and literal sorts.
3. The written tree size including variables and application nodes.

If historical EP fails in the table, such a minimum exists. All strict subtrees handle their assignments. A failure cannot be a leaf. The last operand must reduce to a lambda by the first test, and so must the operator. No variable head is possible. A sort or type leaf cannot take an argument.

### Prefixes and auxiliary projections

For an unsaturated head contract the supplied arguments and keep the remaining lambda binders. To use the first test from the outside in, check each outstanding domain and the recorded return at its specified sort, and the terminal body at that return. Work under arbitrary successive repaired domains as there. Products in these obligations use the product case of the same test, **one field at a time**. This is a finite decomposition. Only compare the costs of the individual applicative obligations, never their sum.

* For I and K the domains and terminals are variables, sorts or individual parameters. After saturation continue with the selected parameter followed by the remaining list. This removes the head and uses no operand twice.
* For P the returned product and for L the returned lambda require C, V y e and, in the latter case, b y e at a fresh y. If L has received y as well, continue with b y e and the remaining list using that actual y. P has no trailing operands because its assignment is a literal sort.
* For S before receiving x the only additional tests after decomposing the products are c x e e, v x e y e, v x e (g x e) e, and f x e (g x e), with x,y still fresh and any as yet missing parameters represented by fresh variables. This follows by reading the five domains and final return above. Each supplied parameter occurs at most once in each separate tree.
* Every projected domain or remainder first consists of some of the same binders and ends in a field just listed, a parameter or a sort. In particular projection of the remainder after g keeps the binder of x. The numbers for I,K,P,L,S are 1,3,2,3,5. Neither projection reaches a supplied x in the S case. In a codomain projection at position j, the jth binder remains **before** its dummy. In further projections, the inspected prefix shrinks to at most j−1, and the new parts of the assigned type are products ending in a sort. This proves the same property at every projection by induction. A fully applied projection returns an expression assigned a sort, so has no trailing argument.

Thus these tests all decrease, losing the head, with no increase from fresh variables or literal e. For S the decrease in the first coordinate is already strict. This proves the whole prefix assertion without estimating any beta reduction length inside its arguments.

### The only remaining head

A minimum has one of two forms.

    S A c v f g a
    S A c v f g a d l₁ … lₙ         n ≥ 1 .

The case ending at d is impossible since d:e cannot reduce to a lambda. In the first case the surviving lambda is λd:e.f a e (g a e). Its domain already works. One of the following must fail to handle its indicated assignment, possibly in the extended context.

    f a e (g a e)      at v a e (g a e) e
    v a e (g a e) e    at r .

Indeed the first test combines these replies at exactly the required rule (e,r,e). In the second case H fails at f a e (g a e) l₁ … lₙ at the original result class, by conversion. Counting the S leaves in each possible failed reply gives respectively

    σ(a) ≥ 1 + σ(A) + σ(c) + min(σ(v),σ(f)),
    σ(a) ≥ 1 + σ(A) + σ(c) + σ(v) + σ(d).

In particular **at least two S leaves are necessary**, one at the head and another inside the duplicated argument. The calculation establishes H for every tree with at most one such leaf, including applications at dependent domains and without any bound on the other leaves. It does not bound the number of copies produced by beta reduction. This is one place where using arbitrary R-valid contexts for the minimum is essential.

## Fourth test. Count a shared application just once

Choose a **different** minimum. Do not assume the preceding two numerical inequalities for this one. In front of the three coordinates put the following number w(t), computed in the single ambient context of the tree.

Count each distinct **proper** labelled application subtree u z once unless

* z is a literal sort, or
* the assignment of u z is convertible to a product with domain e.

Equality for sharing is literal equality of labelled trees, including variable names, up to alpha in the leaves. Compare neither the sizes of ordinary proofs nor the sizes of leaf implementations. The exemption depends only on the class already determined by the labels. It persists in the weakened contexts used below. The measure need not be computable.

Each proper subtree again has a smaller tuple. A fresh application in the prefix tests c x e e, v x e y e, v x e (g x e) e, b y e, g x e costs nothing. At a nonliteral operand the next domain there is e. At f x e (g x e) there is at most **one** new charge, the last application. All these statements remain true on substituting an arbitrary a for x. There is no such charge at a projection, since the S body itself never occurs in its assigned type.

When a head is saturated with trailing arguments, a surviving application of a trailing argument has its old assignment class up to conversion, but might have lost a syntactically identical copy. For I,K,L replace **every** occurrence of the same labelled consumed prefix simultaneously, including any in trailing operands. No occurrence contains another copy properly. Every old ancestor then maps to just one new ancestor, with the same assignment class by the specializations of test two. A literal sort operand stays one. Thus no old charge on these ancestors has to pay twice. The new internal applications for L cost zero. The first three old coordinates do not increase and the head count among nonsort nonvariable leaves drops if σ stays equal. This handles the possible sharing in the easy cases. For S we will count only in the absence of a specified shared prefix, so the relevant ancestors are already unique.

For a head S, each of the following, when proper,

    S A c v                S A c v f

costs one. The supplied operand has a product type and cannot be a literal sort. The next domain is a product, never convertible to e. The next node S A c v f g costs one when proper if A ≢ e. These statements use the **designated** typing, whatever alternative types a raw atom might admit.

One detail explains the choice of **proper** subtrees. In a body check with no trailing arguments the only potentially charged new application is now the root, so costs nothing. In a check that generalizes the displayed a to x:e, the final result assignment might cease to be convertible to a product with domain e. We will need no exemption there. Including the root and ignoring this change would leave a gap.

### Necessary reuse

A minimum again has one of the two forms in test three. No prefix before a can fail, since all the new applications in each separate check are free and σ drops. The same comparison gives further restrictions.

* **Surviving lambda.** The operand a must contain the complete labelled prefix S A c v f g. Also σ(a) ≥ 1 + σ(A) + σ(c) + min(σ(v),σ(f)).
* **Trailing list.** Some retained operand among f,g,a,l₁,…,lₙ must contain S A c v. If A ≢ e, some retained operand must contain S A c v f. When A ≡ e and this longer sharing is absent, the list cannot be used unchanged after replacing both displayed a by a fresh x:e in f a e (g a e) l₁ … lₙ.

In the first case a must expose a lambda, hence A ≢ e. No new application costs anything, either in the body or in its recorded return. Without an occurrence in a, the node through g, which costs one, is lost in both tests. It cannot occur inside one of its own parameters. In any tie σ cannot drop at a failed test, giving the numerical bound as before.

For the second case, if the prefix through v is absent from the retained operands, the two charges through v and f are lost. Similarly absence through f when A ≢ e loses the charges through f and g. No application ancestor taking a trailing operand can have a copy in those retained parts, since it would contain the supposedly absent prefix. The new ancestor assignments are convertible to the old ones. This pays strictly more than the one possible new charge at f a e (g a e).

For the last assertion assume instead that the generalization to x:e is legal. The same comparison loses at least the charge through f. Each proper trailing ancestor still has the old exemption if it had one. Indeed for an exemption coming from the next domain, that domain after generalization must be convertible to the class of the **unchanged next operand**, which is independent of x since we kept its labels. The old domain was convertible to the same class. There is no such argument at the final node, which is why we omitted it. In a tie σ strictly drops, so the generalized application handles its assignment. By minimality a has H at e. As it cannot expose a lambda, project a request to the open expression with x and to a common request on all copies, as in test one. The reply at a is exactly at e, so substitute it in the open R reply. The resulting target class agrees with the original one by ordinary substitution and the labelled tree property. This contradicts failure.

In fact when there is no sharing through f, σ(a) must satisfy the trailing inequality of test three, since in this case w does not increase upon contracting the body. Also a cannot be convertible to e. In that case substitute **literal** e in the body comparison, preserving the trailing classes and losing σ strictly. Finally when the first trailing argument is at a domain convertible to e, the new charge at f a e (g a e) disappears. Then loss of the prefix through g if A ≢ e, or through f otherwise, suffices for a strict decrease.

This proof compares **two independently minimized failures**. In particular it does not import any count from test three when w increases. It also concerns literal repetition in the selected tree. Changing the stock instance, converting a subterm or erasing labels can change which repetitions are present.

## Fifth test. Remove the exception for the universal problem

Assume failure in any specification. Pass to an **old finite table** with failure by [C024](../research/claims/C024.md). Apply test one in the old table to obtain a sorting with no R answer anywhere below its subject. Transport it to the [two-fresh-sort extension](2026-12-15-applicative-generators.md#first-test-allow-an-input-for-every-sort). This is still a failure of H at the chosen sort. The context is R-valid by transport and clean since it was ordinary in the old table. So is the old subject and hence every reduct. Any R reply there would reflect to the old table. This argument does not require reflection of arbitrary ordinary conversions.

Compile the **old** derivation, including the sortings for its context, using the stock of the extension. Enrich the ordinary rules with formation proofs at applications in the old table before transporting. Only use of the [abstraction construction](2026-12-15-applicative-generators.md#fifth-test-abstraction-repeated-at-arbitrary-depth) can add an S function leaf. Each time, the variable being abstracted is an original bound variable with A:p and **p old**. This holds also for constructing the return witness in an application. Its domain is exactly the domain of an old product formation. Inside one abstraction the induction on the data, including its side trees, keeps the same abstracted variable and p. Prefix construction uses projections as additional leaves, without abstracting over their internal variables. A former top sort p can now use p:h as needed, which does not change p itself.

Consequently the resulting tree uses only S function leaves with this restriction on p. Minimize as in test four over **all** such trees in all R-valid contexts of the extension. Other leaves may be left unrestricted. Every residual test in the proof stays in this class, since no new S function leaf is used. At an S head we still have A:p at the specified old p. If A ≡ e, ordinary subject reduction and generation force e:p, impossible. Thus the exception A ≡ e disappears everywhere in this minimum.

In particular universal failure forces a tree of one of the two displayed forms in test three with literal sharing **through g inside a** at the surviving lambda, or **through f in a retained operand** with a trailing list. Conversely an H failure on any such legal tree refutes universal EP. None of this asserts that an arbitrary failure in the enlarged table descends to the starting table. Nor does the minimum select subterms of the starting judgment. This distinction avoids imposing a head pattern contradicted by the [paired-binder test](2026-12-14-head-test-limit.md) or selecting a closed normal instance without the local suffix.

## Sixth test. Can a diagonal separate the two inputs?

Try a function h on independent inputs x,y:A under the **generic** S telescope A,c,v,f,g, and require that identifying y with x give the S computation

    h x x ≡ f x e (g x e) .

Here h is defined before x and y, and h x y must have an ordinary typing. The displayed target is normal. Identification is a renaming, which admits reflection of compatible reductions even without injectivity. Thus h x y reduces to f t e (g u e) with t,u each one of x,y. The variables f and g are fixed, with no other preimage. By ordinary subject reduction and generation the assignment of g u e must be convertible to the domain required at f t e. That says

    c u e e ≡ c t e e .

Both sides are normal with rigid head c, so u=t. Hence it is impossible to leave the two surviving uses on different inputs before identification. This refutes the direct proposal even if h can perform further reductions on open terms. It does not refute a construction which also supplies a proof of equality with a computational rule, or one which already duplicates one input internally.

### Narrow kernel checks

The two questions were whether an old p really precludes A ≡ e without functionality and whether an arbitrary renaming reflects a comparison to a normal target. The following stdin checks use the existing ordinary generation, subject reduction, confluence and renaming results. No axiom of injectivity of the renaming is assumed.

```lean
import FrontierResearch.Uniqueness
import FrontierResearch.UpperCallShape
namespace FrontierResearch.Reuse
open Tm
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {A m n : Tm S} {p e : S} {ρ : Nat → Nat}

theorem guardOld (h : D P Γ A (sort p)) (no : ¬ P.ax e p) :
    ¬ Conv A (sort e) := by
  intro c
  obtain ⟨_, r, t⟩ := c.join
  rw [t.fromSort] at r
  cases Uniqueness.view (Subject.reduction h r) with
  | ax a q => exact no (Uniqueness.sortEq q ▸ a)

theorem pullNormal (h : Conv (m.ren ρ) n)
    (normal : ∀ u, Red n u → u = n) :
    ∃ k, Red m k ∧ n = k.ren ρ := by
  obtain ⟨u, r, s⟩ := h.join
  rw [normal u s] at r
  exact UpperCall.pull r

#print axioms guardOld
#print axioms pullNormal
end FrontierResearch.Reuse
```

Both axiom lists are propext and Quot.sound. This checks only the two lemmas, not the compilation, sharing argument or the entire diagonal calculation.

## Outcome

Historical EP remains **open**. The opposite [printed orientation](../research/claims/C001.md) is refuted separately. The loss of a cofinal assignment cannot first occur on the linear part of the stock. Even the duplicating leaf needs a repeated partial application in the second minimum. The obstruction is reuse of a closure in a retained operand, which can keep its charge after the head has been consumed. Next test whether distinguishing separate dummy inputs by fresh sorts forces the repeated prefix to implement a genuine old abstraction.

The calculations were checked against the ordinary application and introduction premises, including unbounded extensions, and independently reviewed. The review supplied the nonfunctional delay control and tightened the sharing count. The final-root qualification was necessary to justify generalizing an actual with dependent trailing operands. Neither tree minimality nor repetition by itself supplies a missing R proof or a negative witness.
