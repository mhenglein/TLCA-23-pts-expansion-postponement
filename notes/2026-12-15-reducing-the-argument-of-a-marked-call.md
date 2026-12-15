# Reducing the argument of a marked call

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7747679172) · [Problem](../research/problem.md)

## Route before investigation

Try to handle the application f a in every PTS whenever both components handle at the types used. This is [C013's application problem](../research/claims/C013.md). Start from [the normal-argument result](2026-12-15-requiring-all-requests-at-a-type-argument.md#seventh-test-use-the-actual-returned-assignment-in-c087). In the marked substitution of [C087](../research/claims/C087.md), [C101](../research/claims/C101.md) and [C102](../research/claims/C102.md) let the argument develop with the body. Use the two handling hypotheses separately **after** identifying the reductions required on each side. Test both their exact typing and the assignment of the resulting application. Then examine the [polymorphic identity](../research/claims/C092.md) and [tree cases](../research/claims/C105.md) with the unbounded local scope intact. Pivot within eight unsuccessful attempts. Use lean through stdin on the substitution and dependent-return risks.

## Result

**Historical expansion postponement remains open.** In an arbitrary PTS, a dependent application can use arguments which keep changing, including arguments with no normal reduct. Below there are two positive results and two limits. The comparison used to obtain the results fails on **every** restricted [C092](../research/claims/C092.md) instance. Restricting to instances with no finite cofinal set of answers still gives an equivalent EP test. The [printed rule](../research/claims/C001.md) remains refuted.

## First test. Ask both sides again

Work in one context Γ. Write R for typing with reductions of assignments only. As in [Root](../formal/FrontierResearch/Root.lean#L144-L151), H(a,A) means

    for each a ↠ u there are u ↠ c and A ↠ T with Γ ⊢R c:T.

Write J(a,A) if for each request one can choose a reply c,T satisfying one of

* [Ready(c)](../formal/FrontierResearch/NormalReturnShape.lean) from C087,
* [LastCall.Fits(c,T)](../formal/FrontierResearch/LastCall.lean) from C101,
* [SortInputs.Fits(c,T)](../formal/FrontierResearch/SortInputsTrack.lean) from C102.

Only the reply has to pass. The alternative may vary. The tests retain all their defining restrictions including the recursive quantification over raw supplies in Ready. They make sense even for nonnormal c. Each test persists when reducing T. The second uses normality of T and the third uses Fits.red. Joining assignments thus gives invariance of J under conversion of A.

**Two theorems.** There is no normality or original typing hypothesis on f, a, A or B.

1. H(f,Πx:A.B) and J(a,A) imply H(f a,B[a/x]).
2. If every reduct of Πx:A.B has a further reduct with some R sort, then under J(a,A) the same holds for B[a/x].

In particular J follows from H alone in either of the following cases, allowing conversion of A.

* A is a [C101 chain](../research/claims/C101.md). It has normal nonproduct domains with independent returns, allowing a last product with a dependent normal nonproduct codomain, or is simply a normal nonproduct. Reduce the actual assignment to this normal type.
* A is [Whole](../formal/FrontierResearch/SortInputs.lean), a row of i literal sort domains followed by any expression with no product reduct. A need not be normal. By ordinary typing of the reply and generation through each leading lambda, c has at most i leading lambdas. Join its assignment to the given row. The row survives reduction.

Here a nonproduct condition means no product reduct. The codomain of the last product in a chain and the final expression of a row may become products after supply. These results concern replies to **every** subject reduction at the indicated assignment or, in the second theorem, with some sort. No R subject reduction is used.

## Second test. Compare one development

Let D be complete parallel development. Write F(c,z) for [tr](../formal/FrontierResearch/NormalReturn.lean) on z, marking just x and supplying c for it. On each application originally headed by x, contract if the translated function is a literal lambda. Do this from the inside out. Then z[c/x] ↠ F(c,z). The translation is monotone separately in z and c. For the second assertion apply [substitute](../formal/FrontierResearch/NormalReturn.lean) with the two outside substitutions both the identity.

Suppose a reply c:T passes one test, Γ ⊢R T:p and Γ,x:T ⊢R z:E. Then

    D(F(c,z)) ↠ F(Dc,Dz)                                 (1)
    Γ ⊢R F(c,z):V     for some E[c/x] ↠ V.                (2)

For (2) use the existing R translations of [C087](../formal/FrontierResearch/NormalReturnTyping.lean), [C101](../formal/FrontierResearch/LastCallTyping.lean) or [C102](../formal/FrontierResearch/SortInputsTyping.lean). The first two give F(c,E) exactly. The third can further shorten a final codomain to a sort by [End](../formal/FrontierResearch/SortInputsEnd.lean).

For (1) generalize to simultaneous maps σ,τ with D(σi) ↠ τi for each i. Unmarked images of σ are non-lambdas. Keep the initial marked image tests for σ in the respective proofs. For C101 and C102 also keep the ordinary substitution map and ordinary typing of z. Drop normality of images. No tests on τ are needed. The target of the comparison is the translation of Dz with **τ**. The new variable case is exactly the hypothesis on images, which lifts under a binder since development commutes with weakening. At an original redex reduce the developed translated body and operand by induction and use the original forward substitution law. At an unmarked non-redex the translated head stays a non-lambda before development. At a marked contraction the argument is a non-lambda or the bound variable is never applied in its body, by the respective spine argument on **σ**. This suffices to commute development with plugging there. At a marked application with a non-lambda operator, develop both components and take the marked step if it has become available. These arguments are those of the original comparisons with the two substitutions kept separate. Specialize to τi = D(σi).

## Third test. How to pay for an arbitrary request

Fix a conclusion Q on terms. Suppose after **every** a ↠ u and b ↠ v one can find u ↠ c and v ↠ z satisfying (1) and Q(F(c,z)). Then every reduct of b[a/x] has a further reduct satisfying Q.

Indeed prove by induction on k that Dᵏ(F(u,v)) has such a further reduct for all u,v. Choose c,z and use monotonicity of translation and development. At zero use Q. At k+1 apply (1) under k developments. Restart on Dc,Dz with k. For a request from b[a/x], take k the number of parallel steps and use [the development bound](../formal/FrontierResearch/Delay.lean#L6-L21), followed by monotonicity applied to b[a/x] ↠ F(a,b). Only finitely many fresh choices are used. No assertion is made that an arbitrary reduct of c still passes.

For theorem 1, if f has no lambda reduct use [neutralStep](../formal/FrontierResearch/Spines.lean). Otherwise choose f ↠ λx:L.b and reduce f a to b[a/x]. Confluence permits working from here. For u,v as above, use J to choose c:W with A ↠ W. Ask [matchBinder](../formal/FrontierResearch/Functions.lean#L106-L124) at λx:L.v with this actual proof. It gives

    W ↠ K       v ↠ z       B ↠ C ↞ E
    Γ ⊢R c:K    Γ,x:K ⊢R z:E    Γ ⊢R Πx:K.E:s .

The fit persists at K. Use (1) and (2). Join V with C[c/x] below E[c/x]. The join reduces from B[a/x], since a ↠ c, and is assignable to F(c,z) by reduction. This supplies Q at each choice. It is important here that K is a **new** annotation supplied by the function hypothesis. Transport of z across an arbitrary change of declaration would require a separate proof.

For theorem 2 start with b = B. Request a sorted product after reducing its domain to W and its codomain to v. This supplies K,z by product inversion, with E a sort. Thus V is exactly E. Apply the same induction with Q being the existence of any R sort.

### A case without normal forms

Use e:e with (e,e,e). Take M₀:e in the [cofinal family](2026-12-14-product-depth.md#the-cofinal-family), in ★ or copied into Ω⁺ at e. Put

    a = λX:e.M₀                       A = e → e
    f = λp:A.λx:p e.x                 B = p e → p e .

Both assignments hold by R, with Πp:A.B for f. The normal f handles. For a use a sorted later stage of M₀ at e under the unused binder, by weakening. Hence theorem 1 gives H(f a, a e → a e) at a dependent return. The argument and the requested assignment both lack normal reducts. Indeed M₀ has reducts with arbitrarily many literal products on the path following domains. These survive further reduction. A finite normal form would have to contain them all by confluence. This example separates the hypotheses from those of a rule requiring a normal operand reduct. There is also a direct proof by the same family for this particular application.

## Fourth test. No return to the C087 translation

Use the [restricted C092 input](../research/claims/C092.md#the-more-restrictive-test). Write the normal closed prefix as Z, its normal supply as q₁,…,qₙ with n positive, L = ΠZ.e, and E = ΠΔ.k (λd:e.g e) with |Δ| at least two and above an arbitrary prescribed lower bound. The declarations have normal R-sorted sources. The closed normal qᵢ have R assignments **convertible** to the successive specialized declarations. In the source k (λd:e.g e) has R sort e. Write

    I = λX:e.λx:X.x          f = λz:L.z q₁ … qₙ
    m = x (L → e) f (λZ.E).

Here x has type ΠX:e.X → X. Both m and I are normal. The three marked steps give

    F(I,m) = (λZ.E) q₁ … qₙ = V.

**For every such input D(V) cannot reduce to V.** Follow applications into their functions and lambdas into their bodies, stopping at the first product. For terms where this succeeds, the length counted before the product is unchanged by substitution and cannot increase under reduction. At a beta step on this path the body still has such a path, so two nodes disappear. At a step off the path nothing changes. The initial length is 2n. Development contracts the innermost pending application, shortening this path. This argument needs no restriction on reductions in the annotations, operands or local telescope. It would be false to use this path bound through an arbitrary variable.

Thus (1) fails with these two normal inputs. Even covering requests by translating further reducts of the original two inputs fails. D(V) is a request below m[I/x], and there are no choices other than I,m. The failure applies even to successful instances. In particular J at I and its displayed type cannot follow from handling, since the normal R-typed inputs would then give (1) by the second test. The proof failure is independent of whether the later return has any R sort.

## Fifth test. Can one choose a finite collection of different answers?

A finite set of **literal terms** for one fixed instance would suffice if every reduct of the instance could reach a member of the set with the required typing. Even dropping all typings, a finite set cannot suffice if there are reducts with arbitrarily many literal products on the path following product domains. Further reductions preserve any such lower bound. This argument applies to any convertible starting term by confluence. It also excludes a nonempty finite set of convertible representatives in which each member's complete development can reach a member. Iterating that condition covers all requests by monotonicity and the development bound.

Here is a way to force the obstruction in the actual assignment needed at a retained lambda. The proof is informal. It builds on the [normal parameters and cofinal family](2026-12-14-product-depth.md#normal-parameters) for [C018](../research/claims/C018.md), and the [unbounded depth control](2026-12-15-domains-for-individual-uses.md#check-on-the-unboundedness-used-above). Use ★ at e, or the same e-only derivations inside Ω⁺. Distinguish the term δ below from the telescope Δ.

### Change the frame

Keep P, U, O, σ x, Dᵢ, Jᵢ, Eᵢ, Qᵢ, δ, Cᵢ and S c exactly as in that family. Here P X = X → e, O is the normal parameter of type U, δ = Q₀ and σ x = x U τ. For a parameter Y of R sort e use

    G_Y(X) = Πh:((X → X) → e). Πp:Y. h (λz:X.z)
    Hᵢ[Y]  = λx:U. λy:σ x Qᵢ. λc:Eᵢ(x). G_Y(c δ y (S c))
    Mᵢ[Y]  = Cᵢ δ Hᵢ[Y] Cᵢ₊₁
    A₀     = Πp:P U.J₀(p) → p O
    N(c,Y) = c δ H₀[Y] C₁ .

All binders avoid Y. The only formation change is the product over p:Y inside the frame, using weakening and (e,e,e). The previous R assignments of Hᵢ and Mᵢ, ending at sort e for Mᵢ, still hold. More explicitly the argument c δ y (S c) in Hᵢ has R sort e by the original assignment joins. Form the frame with that exact sorting and introduce the same binders. C₀ has the normal type A₀, since D₀(O) is O. Therefore for variable c:A₀ the old joins in applying C₀ to δ, H₀[Y] and C₁ work verbatim for c. When Y is normal, N(c,Y) is normal. In particular the input H₀[Y] is normal because the computation inside its frame is headed by its bound c.

For a normal Y the old development proof gives

    D(Mᵢ[Y]) ↠ G_Y(Mᵢ₊₁[Y]).

Only Cᵢ δ is initially a redex. The step on Hᵢ[Y] with the changed x still reduces to Hᵢ₊₁[Y] by the two annotation reductions, leaving Y untouched. Development commutes with forming G_Y on its argument. Hence G_Yⁿ(Mᵢ[Y]) for n,i arbitrary has R sort e and supplies cofinal replies for M₀[Y]. This also works in open contexts. The displayed **raw reduction** and the existence of arbitrarily deep frames require only normality of Y. In particular no infinite reduction supplies a typing by itself.

### An assignment spectrum in place of C115's singleton

Use [C089 Seven](../research/claims/C089.md#tests) with full normal source telescope Z (now **including** the locals) and its supply θ to Γ. Let E = k (λd:e.g e), R-sorted at e in Z. The target Γ is R-valid of length at least two and above the given bound. Closed normal inputs are supplied first with convertible R assignments. Then the locals are retained in order at R-sorted convertible declarations. Thus Eθ = E, including its two free indices. Prepend c:A₀ to the **oldest** end of Z and supply C₀. Use fresh names or the corresponding shifts throughout. Define

    W = (λc:A₀.λZ. e → N(c,E)) C₀ θ                  V = M₀[E] .

In Γ the term W has R sort e. Form the body in the source before abstraction, use the mixed product rules and apply the closed abstraction to the supply, joining assignments as in [C115](../formal/FrontierResearch/Penultimate.lean#L33-L42). Its weak head reduction leads to e → V. It has not reduced inside V.

**The R assignments of x e in Γ,x:W are exactly the reducts of V weakened past x.** Reduce the variable assignment to that product and apply, then reduce as desired. Conversely [principal](../formal/FrontierResearch/SortArgumentProduct.lean#L24-L31) puts each assigned type below this return. No other assignment can be obtained by picking a different exposed product.

For this one input the following are equivalent.

1. E has any R assignment in Γ.
2. Some R assignment of x e has an R typing of its own.
3. Every R assignment of x e handles at e.

For 1 to 3, ordinary substitution gives E:e in Γ. Any R assignment of E reduces to e by [fresh-sort isolation](../formal/FrontierResearch/FreshApplied.lean) in [these two systems](../formal/FrontierResearch/FreshAppliedFinal.lean#L44-L50). Indeed a nonconvertible assignment would exhibit a clash ending on the e side at a sort jointly possible with a different one. The end on the e side must be e. Thus Γ ⊢R E:e. Use the cofinal family above, weakening under x. For 3 to 2 use V and request a typed reduct. It too is an assignment.

For 2 to 1, **every reduct of V contains a copy of E**, weakened to its position. To see this replace E uniformly by a fresh placeholder r. Its instance E is normal and a non-lambda. By [pull](../formal/FrontierResearch/StationaryArgument.lean), reductions lift step by step to the generic expression M₀[r]. Each generic reduct still contains r. Indeed M₀[r] reaches G_r(M₁[r]), whose product over p:r persists in every reduct. Join with that expression. A missing free variable could never return. Consequently the copy exists before joining as well. From an R proof at the chosen assignment read a proof at that occurrence, descending through the term formation rules and dropping changes of the assigned type. Remove all intervening binders and x by [strengthening](../formal/FrontierResearch/Thin.lean), since the subject is the weakened E and Γ is valid. This proves 1.

In particular, existence of a sortable assignment in **every** such spectrum is equivalent to EP for ★ and to universal EP for Ω⁺, separately for each lower bound. Failure would make every assignment completely untypable. The ordinary sort e of the returned expression does not answer this question. This variation sacrifices [C115's uniqueness](../research/claims/C115.md) to force infinitely many different requests **at that return**.

## Sixth test. Closed calls with no finite set of answers

After n+1 unfoldings there are at least 3ⁿ disjoint protected copies of E. Each G has three recursive sites, the two sides of the arrow X → X and the annotation in the identity supplied to h. All are under products or their fields and the variable-headed application with h bound there. None can be erased or changed above the next frame. At each of the 3ⁿ innermost frames the domain of p is E, which is normal. The product-domain depth is at least 3(n+1). From **any** assignment we can reach a term with these bounds by joining it with the chosen unfolding.

Use the same construction for [C092](../research/claims/C092.md). Keep the longer closed prefix starting with c and its actual C₀. Keep the old local suffix and append

    x : e → N(c,E)                 y : (e → N(c,E)) → e .

End with y (λd:e.x e). Both declarations are normal and R-sorted in the source, where the final seven nodes have sort e. In the corresponding target use W for x and (λc:A₀.λZ.(e → N(c,E)) → e) C₀ θ for y, weakened past x. Both are R-sorted at e and convertible to the required declarations. All newly formed arrows use the literal sort e. Thus these are again C089 data with an arbitrarily long local part. In the closed C092 test the **closed prefix alone** is supplied and all locals including x,y are bound in the final product.

Suppose E had no R typing in the old Γ. In the new target, inversion of any typing of the final seven nodes would type the lambda, hence sort an assignment of x e under the unused d. The principal assignment calculation survives weakening. Dropping d and y would contradict test five. Equivalently one can see permanent loss on the closed product directly. After supplying the closed prefix, reduce each specialized old local domain to a common reduct with its chosen target declaration in Γ. These reductions take place under the preceding binders, whose variable names are fixed. If any further reduct of the product had an R sort, invert it through the old locals. At the x declaration one would get a sorting of a reduct of e → V. Reopen the old locals in Γ. Their target variables can take the further reduced declarations exactly by reducing assignments, so ordinary same-variable **R substitution** applies. Invert the arrow and drop its unused argument. This would sort a reduct of V in Γ, impossible by the same occurrence argument.

That product with domains joined is reachable from the closed test M. By the development bound, some complete development of M would be permanently lost, necessarily at a round at least six by C092. Conversely EP gives the exact R sort e at every round by ordinary subject reduction. This proves the equivalence with EP for this subclass, with no need to assume any particular round of failure. For the growth assertion take the product with the closed prefix supplied. The codomain in the domain of x is V. This fixed address persists under reduction, as do the n+1 frames after their exposure. Consequently no finite collection of literal replies can be cofinal for any one of the new closed calls, whether or not it fails. This also holds for a successful choice. For example start with no old closed parameters and old locals g:e → e, k:(e → e) → e, with unused earlier declarations at e if needed, mapped identically. In this case all specialized old declarations stay normal. Use the cofinal sortings at V in both the x and y declarations, choosing a common later stage for their two copies by confluence and the cofinal family. The final seven nodes then sort directly and so does the whole product. Transfer back by confluence.

A finite description **generating** an infinite family of replies is entirely consistent with this obstruction. The argument concerns concrete terms, independently of how they are represented.

## Focused checks

Local base `da88086d66e354e19311ab7dd9c58cc046528a46`. Lean 4.33.1, one thread, using the existing imports. The following two inputs are separate. They concern tests one through four. The modified C018 family, occurrence argument and C092 equivalence in tests five and six are ordinary proofs only.

The first input reuses the source of the three spine comparisons. To reproduce it in `formal/`, run this Python block through `python3.12 - ../notes/2026-12-15-reducing-the-argument-of-a-marked-call.md` and pipe its stdout to `lake env lean --stdin`. It makes local copies in fresh namespaces in the input stream, omits the normality fields, supplies a second map and passes its pointwise hypothesis through the induction. The previous R typing results are imported unchanged. The first Lean block is appended by the generator.

```python
from pathlib import Path
import re, sys

def source(name):
    return Path("FrontierResearch", name + ".lean").read_text()

def between(s, a, b):
    return s[s.index(a):s.index(b, s.index(a))]

def moving(s):
    s = s.replace("  nf : ∀ i, NF (σ i)\n", "")
    s = re.sub(r"  nf := by.*?(?=  (?:heads|plain) :=)", "", s, flags=re.S)
    s = re.sub(r"  \| var i =>\n    have e := \([hv]\.nf i\).*?  \| sort =>", "  | var i => exact w i\n  | sort =>", s, flags=re.S)
    return s.replace("(tr k σ (dev m)) := by", """(tr k τ (dev m)) := by
  have liftW {s t : Nat → Tm S} (h : ∀ i, Red (dev (s i)) (t i)) :
      ∀ i, Red (dev (lift s i)) (lift t i) := by
    rintro (_|i)
    · exact .refl
    · rw [lift, lift, Development.renames]
      exact (h i).ren _""")

print("import FrontierResearch.SortInputsCofinal\nimport FrontierResearch.Spines")
w = "(w : ∀ i, Red (dev (σ i)) (τ i))"
for name in ["NormalReturn", "LastCall", "SortInputs"]:
    ns = "FrontierResearch." + name
    dev = source(name + "Development")
    if name == "NormalReturn":
        s = between(dev, "namespace ", "theorem devCall") + between(dev, "theorem develop", "theorem advance")
        s = s.replace("(h : Images k σ) :\n    Red", "(h : Images k σ) " + w + " :\n    Red")
        s = s.replace("generalizing k σ with", "generalizing k σ τ with")
        s = s.replace("(j h.upward)", "(j h.upward (liftW w))").replace("(i h)", "(i h w)").replace("(j h)", "(j h w)")
    else:
        a = between(source(name + "Spine"), "namespace ", "end FrontierResearch")
        a = re.sub(r"theorem Fits.product.*?(?=/-- No restriction)", "", a, flags=re.S)
        b = between(dev, "theorem Ordinary.commutes", "theorem fitsNF")
        b = b.replace("T) :\n    Red", "T)\n    {τ : Nat → Tm S} " + w + " :\n    Red")
        b = b.replace("σ T with", "σ T τ with").replace("abs y w _", "abs y dom _").replace("domain w", "domain dom")
        b = b.replace("(j (v.upward x) y)", "(j (v.upward x) y (liftW w))")
        b = b.replace("i v x", "i v x w").replace("j v y", "j v y w")
        c = between(source(name + "Cofinal"), "theorem singleOrdinary", "theorem chainAdvance")
        c = c.replace("(x : R P Γ a A) (v : NF a)", "(x : D P Γ a A)").replace("Subject.sound x", "x")
        s = a + "open NormalReturn (call plug markedRed fire devApp devInst smartDev one)\n" + b + c
    print(moving(s).replace("namespace " + ns, "namespace " + ns + ".Moving", 1))
    print("end " + ns + ".Moving")

token = chr(96) * 3
print(Path(sys.argv[1]).read_text().split(token + "lean\n")[1].split(token)[0])
```

```lean
namespace FrontierResearch.Moving
open Tm Regular NormalReturn
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {A B E T U f a m n b c : Tm S}

open Root (Handles fromLam)
open LambdaInput (Cofinal)

theorem change (r : Red a c) (m : Tm S) :
    Red (tr one (single a) m) (tr one (single c) m) := by
  have h := NormalReturn.substitute (k := one) (l := one) (δ := var) (ε := var)
    (σ := single a) (τ := single c) m (fun _ u => u) (by
      intro i
      rw [sub_id]
      cases i
      · exact r
      · exact .refl)
  rw [sub_id,sub_id] at h
  exact h


abbrev mark (a b : Tm S) := tr one (single a) b

def Fits (c T : Tm S) := Ready c ∨ LastCall.Fits c T ∨ SortInputs.Fits c T

theorem Fits.red (k : Fits c T) (r : Red T U) : Fits c U := by
  rcases k with g|g|g
  · exact .inl g
  · cases g.normal.frozen r; exact .inr (.inl g)
  · exact .inr (.inr (g.red r))

def Replies (P : Spec S) (Γ : List (Tm S)) (a A : Tm S) :=
  ∀ {u}, Red a u → ∃ c T, Red u c ∧ Red A T ∧ R P Γ c T ∧ Fits c T

theorem Replies.handles (g : Replies P Γ a A) : Handles P Γ a A := by
  intro u r
  obtain ⟨_,_,p,q,x,_⟩ := g r
  exact ⟨_,_,p,q,x⟩

theorem compare (h : Fits c T) (x : R P Γ c T) (y : R P (T :: Γ) b E) :
    Red (dev (mark c b)) (mark (dev c) (dev b)) := by
  have w : ∀ i, Red (dev (single c i)) (single (dev c) i) := by
    rintro (_|i) <;> exact .refl
  rcases h with g|g|g
  · have v : NormalReturn.Moving.Images one (single c) := by
      constructor
      · rintro (_|i) k
        · exact g
        · cases k
      · rintro (_|i) k
        · cases k
        · intro _ _ e; cases e
    exact NormalReturn.Moving.develop b v w
  · exact LastCall.Moving.chainDevelop (LastCall.Moving.singleOrdinary (Subject.sound x) g)
      (Subject.sound y) w
  · exact SortInputs.Moving.chainDevelop (SortInputs.Moving.singleOrdinary (Subject.sound x) g)
      (Subject.sound y) w

theorem translate {p : S} (h : Fits c T) (x : R P Γ c T) (y : R P (T :: Γ) b E)
    (s : R P Γ T (sort p)) : ∃ V, Red (E.inst c) V ∧ R P Γ (mark c b) V := by
  have r := start one (single c) E
  rcases h with g|g|g
  · exact ⟨_,r,typed y (singleEnv x g)⟩
  · exact ⟨_,r,(LastCall.chainTyped y (LastCall.chainSingle x g s)).1⟩
  · obtain ⟨_,k,z,_⟩ := SortInputs.chainTyped y (SortInputs.chainSingle x g)
    exact ⟨_,r.trans k.red,z⟩

theorem sweep {Q : Tm S → Prop}
    (pair : ∀ {u v}, Red a u → Red b v → ∃ c z, Red u c ∧ Red v z ∧
      Red (dev (mark c z)) (mark (dev c) (dev z)) ∧ Q (mark c z))
    (r : Red (b.inst a) n) : ∃ w, Red n w ∧ Q w := by
  have go (k : Nat) {u v} (p : Red a u) (q : Red b v) :
      ∃ w, Red (Delay.advance k (mark u v)) w ∧ Q w := by
    induction k generalizing u v with
    | zero =>
      obtain ⟨c,z,l,t,_,y⟩ := pair p q
      exact ⟨_,(change l v).trans (NormalReturn.reduce one (single c) t),y⟩
    | succ k ih =>
      obtain ⟨c,z,l,t,g,_⟩ := pair p q
      obtain ⟨w,j,y⟩ := ih ((p.trans l).trans (Par.id _).triangle.red)
                            ((q.trans t).trans (Par.id _).triangle.red)
      have d := (change l v).trans (NormalReturn.reduce one (single c) t)
      exact ⟨_,(Budget.mapRed (k+1) d).trans ((Budget.mapRed k g).trans j),y⟩
  obtain ⟨k,t⟩ := Parallel.count r
  obtain ⟨w,j,y⟩ := go k .refl .refl
  exact ⟨_,(Delay.bound t).trans ((Budget.mapRed k (start one (single a) b)).trans j),y⟩

theorem combine (gf : Handles P Γ f (pi A B)) (ga : Replies P Γ a A) :
    Handles P Γ (app f a) (B.inst a) := by
  by_cases w : ∃ L b, Red f (lam L b)
  · obtain ⟨L,b,fg⟩ := w
    apply Spines.expandH (n := b.inst a) _ (.trans (.app fg .refl) .beta)
    intro n req
    have pair {u v} (p : Red a u) (q : Red b v) : ∃ c z, Red u c ∧ Red v z ∧
        Red (dev (mark c z)) (mark (dev c) (dev z)) ∧
        ∃ V, Red (B.inst a) V ∧ R P Γ (mark c z) V := by
      obtain ⟨c,W,l,r,x,h⟩ := ga p
      obtain ⟨K,z,E,C,_,_,wk,vz,bc,ec,y,s,d⟩ :=
        Functions.matchBinder gf (fg.trans (.lam .refl q)) x r
      obtain ⟨_,g⟩ := domain s
      obtain ⟨_,m,t⟩ := translate (h.red wk) d y g
      obtain ⟨_,i,j⟩ := Conv.join (.trans (.symm (.red m)) (.red (ec.sub (single c))))
      exact ⟨_,_,l,vz,compare (h.red wk) d y,_,(Root.arg B (p.trans l)).trans
        ((bc.sub (single c)).trans j),.reduce rfl t i⟩
    obtain ⟨_,k,_,v,y⟩ := sweep (Q := fun z => ∃ V, Red (B.inst a) V ∧ R P Γ z V) pair req
    exact ⟨_,_,k,v,y⟩
  · exact (Spines.neutralStep (fun {L b} s => w ⟨L,b,s⟩) gf ga.handles).2

theorem cofinal (g : Cofinal P Γ (pi A B)) (ga : Replies P Γ a A) :
    Cofinal P Γ (B.inst a) := by
  intro V r
  have pair {u v} (p : Red a u) (q : Red B v) : ∃ c z, Red u c ∧ Red v z ∧
      Red (dev (mark c z)) (mark (dev c) (dev z)) ∧ ∃ s, R P Γ (mark c z) (sort s) := by
    obtain ⟨c,W,l,t,x,h⟩ := ga p
    obtain ⟨_,_,m,s⟩ := g (.pi t q)
    obtain ⟨K,z,rfl,wk,vz⟩ := m.pi_inv
    obtain ⟨_,d⟩ := domain s
    obtain ⟨_,y⟩ := codomain s
    have j := Has.reduce rfl x wk
    obtain ⟨_,k,e⟩ := translate (h.red wk) j y d
    cases k.fromSort
    exact ⟨_,_,l,vz,compare (h.red wk) j y,_,e⟩
  obtain ⟨_,k,_,y⟩ := sweep (Q := fun z => ∃ s, R P Γ z (sort s)) pair r
  exact ⟨_,_,k,y⟩

theorem ofChain (ga : Handles P Γ a A) (ct : Conv A T) (h : LastCall.Chain T) :
    Replies P Γ a A := by
  intro u r
  obtain ⟨_,_,p,q,x⟩ := ga r
  have t := h.normal.down ((Conv.red q).symm.trans ct)
  exact ⟨_,_,p,q.trans t,.reduce rfl x t,.inr (.inl (.rest h))⟩

theorem ofWhole {i} (ga : Handles P Γ a A) (ct : Conv A T) (h : SortInputs.Whole i T) :
    Replies P Γ a A := by
  intro u r
  obtain ⟨_,_,p,q,x⟩ := ga r
  have c := (Conv.red q).symm.trans ct
  obtain ⟨_,i,j⟩ := c.join
  exact ⟨_,_,p,q.trans i,.reduce rfl x i,.inr (.inr
    (.row (h.bound (Subject.sound x) c) (h.row.red j)))⟩

#print axioms combine
#print axioms cofinal
#print axioms ofChain
#print axioms ofWhole
end FrontierResearch.Moving
```

For the second input pipe the following block alone to the same Lean command. The hypothesis Path on m holds at index zero for any product. Normality of the entire original body holds by C092.

```lean
import FrontierResearch.SortInputsCofinal
namespace FrontierResearch.SpineCount
open Tm NormalTelescope NormalReturn ClosedReturn
open ExtraArgument.Fixed (NF)
universe u
variable {S : Type u} {b c a m n A B T : Tm S} {j k : Nat}

inductive Path : Nat → Tm S → Prop where
  | done {A B : Tm S} : Path 0 (pi A B)
  | lam {j : Nat} {a b : Tm S} : Path j b → Path (j+1) (Tm.lam a b)
  | app {j : Nat} {a b : Tm S} : Path j b → Path (j+1) (Tm.app b a)

theorem Path.unique (h : Path j m) (v : Path k m) : j = k := by
  induction h generalizing k with
  | done => cases v; rfl
  | lam _ i => cases v with | lam x => exact congrArg Nat.succ (i x)
  | app _ i => cases v with | app x => exact congrArg Nat.succ (i x)

theorem Path.sub (h : Path j m) (σ : Nat → Tm S) : Path j (m.sub σ) := by
  induction h generalizing σ with
  | done => exact .done
  | lam _ i => exact .lam (i _)
  | app _ i => exact .app (i _)

theorem Path.red (h : Path j m) (r : Red m n) : ∃ k, Path k n ∧ k ≤ j := by
  induction r generalizing j with
  | refl => exact ⟨_,h,Nat.le_refl _⟩
  | trans _ _ i l =>
    obtain ⟨_,y,t⟩ := i h
    obtain ⟨_,z,q⟩ := l y
    exact ⟨_,z,Nat.le_trans q t⟩
  | beta =>
    cases h with
    | app g =>
      cases g with
      | lam y => exact ⟨_,y.sub _,by omega⟩
  | lam _ _ _ i =>
    cases h with
    | lam y =>
      obtain ⟨_,z,t⟩ := i y
      exact ⟨_,.lam z,Nat.succ_le_succ t⟩
  | app _ _ i _ =>
    cases h with
    | app y =>
      obtain ⟨_,z,t⟩ := i y
      exact ⟨_,.app z,Nat.succ_le_succ t⟩
  | pi => exact ⟨_,.done,Nat.zero_le _⟩

theorem Path.close (h : Path j m) (Z : List (Tm S)) :
    ∃ k, Path k (NormalTelescope.abs Z m) := by
  induction Z generalizing m j with
  | nil => exact ⟨_,h⟩
  | cons A Z i => exact i (.lam h)

theorem less (Z : List (Tm S)) (l : 0 < Z.length) (σ : Nat → Tm S) (h : Path j b) :
    ∃ k t, Path k (feed Z σ (lam A b)) ∧ Path t (dev (feed Z σ (lam A b))) ∧ t < k := by
  induction Z generalizing σ with
  | nil => cases l
  | cons L Z i =>
    cases Z with
    | nil =>
      obtain ⟨_,v,x⟩ := h.red (Par.id _).triangle.red
      exact ⟨_,_,.app (.lam h), v.sub _,by omega⟩
    | cons X Y =>
      obtain ⟨_,_,u,v,x⟩ := i (Nat.zero_lt_succ _) (tail σ)
      exact ⟨_,_,.app u,.app v,Nat.succ_lt_succ x⟩

theorem noBack (Z : List (Tm S)) (l : 0 < Z.length) (σ : Nat → Tm S)
    (h : Path j m) : let w := feed Z σ (NormalTelescope.abs Z m)
                     ¬ Red (dev w) w := by
  dsimp only
  obtain ⟨_,x⟩ := h.close Z
  obtain ⟨X,b,e⟩ := absLam l m
  rw [e] at x ⊢
  cases x with
  | lam v =>
    obtain ⟨_,_,z,y,k⟩ := less (A := X) Z l σ v
    intro r
    obtain ⟨_,p,t⟩ := y.red r
    have := p.unique z
    omega

theorem restricted (e : S) (L : Tm S) (Z : List (Tm S)) (l : 0 < Z.length)
    (σ : Nat → Tm S) (h : Path j m)
    (v : NF (ClosedReturn.body e L (lam L (run Z σ)) (NormalTelescope.abs Z m))) :
    let u := ClosedReturn.body e L (lam L (run Z σ)) (NormalTelescope.abs Z m)
    ¬ Red (dev (tr one (single (identity e)) u)) (tr one (single (dev (identity e))) (dev u)) := by
  dsimp only
  rw [v.frozen (Par.id _).triangle.red, show dev (identity e) = identity e from rfl]
  unfold ClosedReturn.body ContextStep.sh
  rw [tr,tr,tr, beneath, beneath, beneath]
  change ¬ Red (dev ((run Z σ).inst (NormalTelescope.abs Z m)))
    ((run Z σ).inst (NormalTelescope.abs Z m))
  rw [runInst]
  exact noBack Z l σ h

#print axioms restricted
end FrontierResearch.SpineCount
```

Both inputs succeeded. SHA-256 of generated UTF-8 stdin including its final newline was `1ba5b6bdb4248b79e6d95768cb47824c30daabf09753fb57845a669bf419431d` for the first and `c92a0054a217afbb589de971d950d59948812de364eaad0def7d963de4374d8a` for the second. Axiom reports gave propext and Quot.sound for cofinal, ofChain, ofWhole and restricted, adding Classical.choice for combine. The first attempt to package the comparison matched a variable case in an earlier lemma and did not elaborate. Restricting that change to the case with the old normality hypothesis repaired it.

## Outcome and next question

The proofs of tests one through three use a fresh alignment at every iteration. Test four rules out extending the same comparison to the fixed polymorphic identity with its original three inputs. Tests five and six show why even a finite list of substitute answers can fail. Independent reads checked the quantifiers and Lean signatures, path argument, modified frame, recovery from a retained occurrence and specialization to the closed call. The [paired binders](2026-12-14-head-test-limit.md) still prevent assuming failure must exhibit the two-branch head pattern. No infinite two-branch display or proof of finite escape has been found here.

**Next question.** When the marked call consumes a binder and cannot return to the previous comparison term, can one retain a new obligation on the remaining telescope with the previous actual already supplied? In particular, through a nonnormal dependent domain, which portion of the body's assignment has to be sorted again to type the next retained lambda?
