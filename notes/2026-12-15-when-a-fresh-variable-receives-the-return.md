# When a fresh variable receives the return

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7744657843) · [Problem](../research/problem.md)

## Plan before investigation

The [two-parameter reduction](2026-12-15-after-the-projected-function-is-applied.md#fourth-test-one-fixed-normal-source-with-two-parameters) computes at a variable o before choosing either of its two images. Can one recover a sorting when the computation reaches o with one argument? Follow that particular argument on the unaltered computation. Try to pull its typing through a legal change of declaration, allowing a separate choice at each lambda. Use the [normal telescope data](../research/claims/C089.md), [open exposure](2026-12-15-use-both-annotations.md#fourth-test-pull-a-whole-infinite-tree-back-through-a-substitution), [finite opening](2026-12-15-before-the-next-identity.md) and [paired-binder test](2026-12-14-head-test-limit.md). Check whether the two-branch test or loss of a sort can persist entirely behind this argument. Check which parts are preserved by reduction orders other than the head path. The aim is to solve historical EP or exclude a substantive obstruction. Pivot within eight unsuccessful tests.

## First test. A single use at the head

Use [C089 Seven](../research/claims/C089.md#tests) in Ω⁺ for historical EP in all specifications, or in ★ for EP in ★. In either use e for the distinguished sort. Write ⇝ for weak-head evaluation and ↠ for compatible reduction, in each case allowing the empty sequence. Put

    H = ΠX:e.X → X             i = λX:e.λx:X.x
    A = e → e                  G = A → H → e .

In an R-valid Γ longer than any prescribed ℓ, take a normal lambda f of R type G. After extending by o:A fresh, suppose

    f o i ⇝ o E

with E normal and independent of o. Asking if E has any R assignment in Γ is equivalent to the respective EP. In the forward use of EP obtain the ordinary sorting of E by ordinary subject reduction, application inversion at o and conversion to e with e:e. Drop o, for instance by supplying λv:e.v, and apply EP. Conversely for a Seven failure take the [specific f of the two-image proof](2026-12-15-after-the-projected-function-is-applied.md#why-this-suffices). Here and in the next tests Z is a normal R-valid telescope, σ the list of normal actuals into Γ and

    E = k (λd:e.g e)                 Z ⊢R E:e .

Supply the older prefix by closed normal terms with R assignments in the empty context convertible to their specialized declarations. Keep all younger locals, including g,k last, at R-sorted convertible declarations. The open E in Γ is the unchanged expression E(σ) and has no R typing on failure. For L = ΠZ.e take

    f = λw:A.λp:H.p L (λZ.w E) σ .

By the cited calculation f has R type G, and f o i weak-head evaluates to

    (λZ.o E) σ   ⇝   o E .

All the actuals are passed literally. The calculation never inspects o or the argument of o. Neither fresh variable w,p is repeated in the syntax of f. The number of original local variables is unbounded. This is an equivalent problem even with this restriction on f. It is insufficient merely to give f o i an R typing. It already has R type e, with i of exactly the requested type.

## Second test. Put the same argument in the assignment

Leave the term beginning with λZ just as written. Change the fresh extension to

    α:e → e,  o:Πu:e.α u .

Put m = (λZ.o E) σ. Now m has R assignment **α E**. In the generic telescope, o E has assignment α E, which has R sort e there. Thus λZ.o E has assignment ΠZ.α E, formed by the rules (s,e,e). Join only domains with the supplied assignments, retaining each remaining return. The supply ignores the new variables. Nothing in this calculation needs any typing of E in Γ.

**All R assignments of all reducts of m are exactly α E.** This is a restriction on existing assignments, with no assertion that each reduct has one. It holds for **all** Seven inputs, without assuming failure. More generally one can choose any normal D with R sort e in Γ,u:e, weaken it appropriately and give o the declaration Πu:e.D. Require D[E/u] normal for the equality conclusion. Without that last requirement every assignment in the assertion reduces from D[E/u]. The declaration of α can be omitted in this more general version.

This is a telescope version of the [calculation for partial contractions](2026-12-15-sorting-the-principal-assignment.md#a-fact-about-partial-contractions) with an arbitrary dependent return instead of a prescribed tag. To see the bound, first keep an arbitrary telescope Y outside o and use a literal body o b in it. Throughout, o denotes a fixed fresh variable of declaration Πu:e.D. One may keep any other fixed variables of the prefix. At stage j after the first j actuals are supplied use the partial substitution τ and consider

    (λY₍₊₎.o (bτ)) aⱼ₊₁ … aₙ ,

where the remaining telescope Y₍₊₎ has received τ. Before any contraction between this block and its trailing list, the entire block is tracked by

    ΠY₍₊₎.D[bτ/u] .

In fact, in any context extended at the indicated positions by **any** reducts of the remaining domains, o still has its old lookup. At the bottom, lookup and application inversion give only reducts of D[bτ/u], including if bτ changes internally. Invert each introduction outwards. Its actual domain can have reduced, but it is still below the old one. This proves the stated tracking under arbitrary internal reductions of the block. No validity is being assumed for an arbitrary sequence of changed domains. Only the contexts in the supposed proof are used.

Now handle the trailing list. If none of these application nodes contracts, product projection on the assigned tower and the reductions of the operands suffice. Otherwise the first contraction must be at the first remaining argument. The new expression is below the next stage, by substitution of the reduced operand into the reduced body and the remaining declarations. Apply induction on the remaining length. The bound at both stages is the same D[b(full supply)/u]. This proves the assertion even for arbitrary b and operands with no typing required. Specialize to Z,σ and D = α u. The normal endpoint α E makes every assignment equal. Intervening reductions in unconsumed declarations cannot change any reply.

### Existence on that same reduction cone

For D = α u, in any reduct of m the head calculation can have consumed a prefix. The remaining subject has literally the form above with changed remaining domains, the original remaining list, and o applied to the **same seven nodes** using their current variables. Indeed no actual has a redex, and g,k remain variables throughout. No application inside o E can contract.

In a valid scope with these actual remaining declarations a typing of o E requires an R sorting of E at e. The assignment obtained in the argument proof reduces from e by inversion at o. In particular any typing of the enclosing abstraction forces that sorting. Conversely that sorting suffices for both o E:α E and the sorting α E:e in that scope. So when the remaining declarations have R sortings in order and each remaining actual has an R assignment convertible to the corresponding declaration after earlier supply, it suffices to sort E at e with just those variables still formal. All of this also holds with o:e → e, with outer assignment e. The remaining comparison assumptions persist from the original σ by conversion, even if the declarations reduce. Validity of those declarations in their new prefix is a separate condition.

A sorting under the extra declarations where the subject does not mention them can be strengthened back. In particular, on a Seven failure, **no** R assignment of **any** reduct of m has any R typing. Indeed all those assignments are the same α E. Inversion of a typing of that expression and strengthening would type E in Γ. There is an initial R proof at this assignment, while the normal endpoint o E has no R typing. Conversely this phenomenon contradicts EP already by ordinary subject reduction and EP at the ordinary endpoint. [C115](../research/claims/C115.md) had a unique normal assignment in a normal subject. Here the **whole reduction cone** of the returning expression is constrained even at stages with several pending binders, and its assignment is a normal variable application. The construction does not require proving R preservation for any of those reductions.

## Third test. The last recoverable prefix, with two choices of assignment

Independent review suggested choosing the **largest prefix length** at which there is any R-typable reduct. Make this choice among all compatible reductions from m in test two. Count how many of the written telescope binders have been consumed. The count is well defined on any such reduction history by the shape proof there. Include the empty history. In the Seven failure case the chosen number j is less than the length n of Z, since the final bare o E has no typing.

The same choice of changed remaining declarations works for every normally written family D as in test two, including the constant family e and the family α u. To be precise use Γ,α:e → e as the old context and add o for each experiment. All the remaining declarations ignore α,o. At **any** stage, inversion extracts their R validity and the sorting E:e under that telescope. Both properties strengthen to the scope without α,o, including strengthening each domain after its prefix. Conversely these data suffice to build the proof with the new o by weakening and the formation argument of test two. The remaining comparisons follow from the same original supply. This works also at n. There is no assumption that the unchanged telescope after a partial substitution is valid.

Thus, in one and the same expression of the form

    ((λx:L.λY.o E) a) q ,

the indicated weak-head contraction gives a term with **no R-typable further reduct**, with either fresh declaration. Here Y denotes the remaining telescope, q its remaining actuals, L and the domains in Y may already have reduced, and the notation for E uses the unconsumed variables. The term before contraction has R sort e as its only assignment for the constant choice and R type α E as its only assignment for the dependent choice. In fact every R typing anywhere in either reduction cone has the respective assignment. To see permanence use the maximality of j, including further contractions inside Y. This is a version of [C114](../research/claims/C114.md) with an extra variable-head observation. It does not assert that the original head reduction reaches this particular choice of earlier internal changes. An assignment can remain utterly rigid even when the last proof of it is about to disappear.

## Fourth test. Retaining another application in the return

Work in ★. With the second declaration of o try to retain a further application by the same mechanism. Use the type

    Q(X,b) = Πg:((e → α X) → e). g (λd:e.b)

in X:e, b:α X, with fresh g,d. It has sort e. Suppose there were finite terms bᵢ, Xᵢ for all i ≥ 0 in a fixed ordinary scope such that

    bᵢ ⇝ o Q(Xᵢ₊₁,bᵢ₊₁)            Xᵢ ≡ Q(Xᵢ₊₁,bᵢ₊₁)
    bᵢ : α Xᵢ                      Xᵢ : e             in D .

Require in addition that every R assignment to any reduct of bᵢ reduce from **α Q(Xᵢ₊₁,bᵢ₊₁)**, including under arbitrary valid unused weakenings. The indices need not repeat. Then λd:e.b₀ has ordinary type e → α X₀ and no R typing. Indeed in the product formation of its introduction, the chosen assignment still contains the literal next lambda, since α and g are rigid and compatible reduction cannot remove those applications. Continue in its typing, at the next index with a reduced body. Each move is to a proper subproof. This impossibility is sufficient for failure in ★. It does not require finding the [literal two-branch display](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation) inside this expression. A computation giving the equations without the R assignment bound would not suffice.

Test two gives the exact bound if bᵢ is a telescope call returning o applied to the indicated expression by **literal substitution** into the argument, without any further steps. In particular its body could mention variables filled by a growing list of applications. The question is whether the typings can be made to persist at all stages of such a construction.

### A direct modification of the continuation fails

In the [earlier continuation](2026-12-15-sorting-the-principal-assignment.md#second-test-force-four-successive-requests), try to give the continuing K the body o Q(X,z (step c)), choosing X suitably. There c is a fresh variable at E x, and step c is λp.c p⁺. The continuation is supplied to c Δ y, in a scope where the declaration of c, the fixed predicate Δ and y all omit c. No return of this shape can work with that interface, as pointed out in independent review.

Indeed the domain of the required continuation is determined up to conversion by the declaration of c and the preceding arguments Δ,y. Compute by the first products, giving a domain omitting c. But on the proposed continuation the codomain at z is convertible to α Q(X,z (step c)). Every reduct retains c in the argument of the variable z. Compare the products at a common reduct and project into the codomains, obtaining a contradiction. In particular merely changing X cannot suffice. One must arrange a preceding dependence or change the type of the operator, even though it already has a dependent telescope.

## Fifth test. Even the return indexed by the shifted handler

Use [the modified calculation](2026-12-15-a-certificate-for-the-shifted-arguments.md#fifth-test-make-the-return-depend-on-the-handler-itself) which already makes the handler index available at the return. We rule out **all choices of its type K** for the direct version of test four. Here σ is the operator of that calculation, unrelated to the telescope supply in the first tests.

Recall its ordinary data in ★. Use P X = X → ΠZ:e.Z → ΠT:e.T → e, U as in the calculation, and

    σ x = x U τ                         d x = τ (σ x)
    D x = Πp:P U. σ x p → σ (d x) p
    E x l = Πp:P U. Πy:σ x p. p (d x) (P U) p (σ (d x) p) (l p y) .

Only the literal neutral head of σ x p for variable x, the first two inputs of E x l and the stated typings will matter. In particular all the earlier types are independent of the new names below. Allow also arbitrary older ordinary parameters, including α,o. Let K have ordinary sort e in

    x:U, Z:e, s:Z, T:e, a:T, l:D x, c:E x l .

Use the expression

    Δ = λx:U.λZ:e.λs:Z.λT:e.λa:T.Πl:D x.Πc:E x l.K .

In the open handler with x:U, y:σ x Δ, l:D x, c:E x l write

    R = K[P U/Z, Δ/s, σ x Δ/T, y/a]
    N = c Δ y l⁺ (S c) .

The previously checked ordinary computation gives N the corresponding result at the shifted inputs. With the indicated R a handler may use **any** b:R in this scope. It is important here that x,y,l,c are variables. At the concrete instances the handler recurs through N. A choice b = o Q(X,N) would give the desired syntactic form and suggest using its assignment as the bound. More generally one might try to require the ordinary type R to be convertible to α Q(X,N).

**Exclusion.** No reduct of R contains **any** subterm

    c v y

with these free c and y, allowing further operands and arbitrary weakening. Consequently R cannot convert to α Q(X,N) for any X. This also excludes a b convertible to the proposed o call if it has ordinary type R, by ordinary subject reduction to a common reduct and generation at o. Keep Δ fixed. The same exclusion of c v y holds for any other ordinarily typed expression in the open scope of K extended by extra variables which remain variables under the displayed substitution and are distinct from c,y. Their declarations can mention the abstract inputs, and actual extension declarations must permit the ordinary substitution. When defining Δ itself one must bind any such additional variables inside K. No restriction on the height of the earlier context or the complexity of K is needed.

### Why even internal contractions cannot help

For any reduct of R, there is an ordinary reduct K′ of the open expression such that the given reduct is obtained from K′ by independently inserting **reducts** of the displayed images at their occurrences. At extra binders, lift each insertion without capturing any local names. This is a typed variant of [C077 pullback](../research/claims/C077.md#a-substitution-lemma) with nonnormal images, including a lambda.

Prove this by induction on individual contractions. Internal steps in one inserted image merely update that filling. A contraction between original constructors can be mirrored in K′, with the markings of inserted images copied or discarded by substitution. The inserted terms ignore the intervening binders. The new open reduct is still ordinarily typed by subject reduction. A remaining possibility would require the operator of an open application to be one of the replaced variables, now filled by a lambda. The images of Z and T are a product and an expression headed by x, respectively. The image of a is y. None can reduce to a lambda. The image of s is indeed a lambda, but **s cannot be the operator of any application in an ordinarily typed open reduct**. Its type is the variable Z. Generation, projection and confluence exclude any product assignment. These alternatives exhaust all redexes, including ones under annotations.

None of the images contains c or y except the single variable y used for a. Thus an occurrence c v y lifts to c w a in K′, for some w. To spell out the first part, the whole call cannot be in a filling because of c. Neither can its prefix c v, or the c itself. Hence the two application nodes and the variable c are open syntax. The bare y can come only from a. In the open typing the declaration of c now requires a at a type convertible to σ x w. This has neutral head x, distinct from the head T of the assignment of a. No reduct can join these two heads. This proves the exclusion. The occurrence c Δ y in the proposed comparison survives every reduction of the other side because it has rigid head c inside the retained suspension. Confluence therefore gives the last assertions.

This also explains why giving a later binder a type depending on a is not automatically a remedy. It remains a variable in this calculation. Supplying such a binder by code that can compute is a different experiment.

## Sixth test. Which later arguments could repair the mismatch?

Keep test five, setting

    M = σ x Δ = x U τ Δ .

First supply only P U and Δ for Z and s. By ordinary substitution this leaves an ordinary expression V in the open context

    Θ, T:e, a:T

where Θ contains the older variables and x,l,c. We moved l,c earlier, since neither declaration depends on T,a. Work in this scope without further variables, or extend Θ by any further declarations independent of T,a. M has type e over Θ. Write ρ for the remaining substitution into Θ,y:M, namely T := M, a := y. The proof also applies to **any** V with an ordinary typing there, including the domain of a later product in the telescope, retaining other open variables at their corresponding types when the argument below uses no extra supply. The head c has the declaration of test five.

Allow finitely many successive outer bindings in V and supply the variables in order in the **specialized** context. More precisely allow V to be the body of a telescope in T,a and additional variables z₁:L₁,…,zₙ:Lₙ, with the Lⱼ ordinarily sorted in order. Require each uⱼ at the specialized declaration after its predecessors by ordinary typing. This includes the result of instantiating a telescope of products. No bound is imposed on n. The uⱼ need not be normal.

Assume, at each j, the following.

* uⱼ can be reduced to a term vⱼ in Θ, with an ordinary typing there at some Yⱼ convertible to the required input after specialization.
* Every reduct of Yⱼ has a further reduct with **no subterm reducing from M**, counting weakened occurrences beneath binders.

Then the resulting expression cannot be convertible to any expression for which every reduct contains some c w y. In particular neither α Q(X,N) nor an equality type

    ΠF:(e → e). F (e → B) → F N

with the N of test five is possible in the comparison, the latter for the syntactic persistence statement whenever it is well typed. The second requirement is automatic if Yⱼ has a reduct avoiding x. This covers in particular every list of inputs ordinary in just the older prefix at appropriate types there, even inputs without normal forms. The conclusion also covers **earlier changed domains** because the comparison uses the specialization of each declaration with its predecessors, not the declaration in isolation.

### Moving an arbitrary list before the specialization

Inductively supply the vⱼ while leaving T,a abstract. Suppose the next open declaration is L. It is ordinarily sorted there. We have

    Lρ ≡ Yⱼ

by conversion and the changes of earlier operands. Join to a common reduct and then use the second assumption to reach W with no subterm reducing from M. Since W reduces from Yⱼ, it contains no y either. The independent lifting of test five applies here with just the two images M,y. Both are neutral, so even the open typing condition for lifting reductions is unnecessary. Thus W lifts to a reduct of L with M-reducts inserted at the surviving T's and y at the surviving a's. Neither kind of occurrence exists. Consequently L **itself reduces to W** with the old variables left abstract, up to weakening. By ordinary conversion vⱼ has the required type L in the open context. This proves the induction without choosing a common sequence of reductions of declarations used at different positions.

The final expression with these vⱼ is therefore an instance of an ordinarily typed open term, with only ρ applied at the end. Test five excludes every c w y on its reducts. It is convertible to the requested expression with the original actuals, proving the claim by confluence.

For a fixed declaration and choice of vⱼ:Yⱼ there is a useful way to read this test. If the obstruction is evaded and all vⱼ exist, at least one Yⱼ has a reduct **all of whose further reducts** contain a subterm reducing from the very M. It is insufficient merely to mention x in an input type. This conclusion concerns the open handler, before choosing x or c concretely.

### Implication for the two-branch test

At the same last step, for any ordinary term W₀ over Θ,T:e,a:T, the [two-branch condition P](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation) holds at a reduct of W₀ρ if and only if it holds at a reduct of W₀. In fact this equivalence here is syntactic. One direction is substitution. For the other, lift the reduction as just shown. At the resulting open term each T has been replaced independently by an application with permanent neutral head x, and a by y. No such filling can supply a product, a lambda, or a new head redex, under any of the subsequently entered binders. Thus every step to a product projects to the same step at an open application, with markings copied by substitution. At the required codomain

    Πk:Z.k (λh:X.h b)       or       Πk:Z.k (λh:X.((λv:Y.v) h) b)

the new k,h,v are fresh for the images. Neither the two whole binding forms nor the identity call nor a use of those bound names can have been supplied by a filling. At each selected annotation the relation with independent fillings is still present, including under h. This proves reflection by induction to arbitrary finite depth. The bound is one open reduct for the whole tree. For comparison, the [earlier opening](2026-12-15-use-both-annotations.md#fourth-test-pull-a-whole-infinite-tree-back-through-a-substitution) uses readiness for more general images.

Accordingly in test six after the earlier operands are moved, a positive P on some reduct of the specialized computation would already give P on a reduct of the open one. Use confluence and persistence of P to replace the uⱼ by vⱼ. This does not reflect success before specializing Z,s, nor does it decide P for the open term itself.

With **no later supply** even the two earlier images in test five can be included in P reflection, assuming ordinary typing as there. Lift the reduction with all four images. No new cross-boundary contraction is possible, including on subsequent head paths, by the argument for s in test five, since every open term along those paths is still ordinarily typed in its actual scope. A reduct of Δ starts with multiple consecutive lambdas. It can supply neither an identity nor one of the displayed lambdas. A reduct of P U starts with at least three consecutive products. If it supplies the first product the inspection fails, since the third product could not be the required k call. If it supplies the codomain product the inspection similarly fails. The proof for arbitrary finite paths therefore still works. An operand used in test six need not already have an ordinary typing before supplying Z,s, so the two conclusions have separate hypotheses.

## Seventh test. An argument which makes the forbidden application appear

The type restriction on the later inputs has real content. In this test write

    Q₀(V,w) = Πg:((e → V) → e).g (λd:e.w) .

It has sort e for V:e and w:V. Under the seven variables of test five take the following K, with the indicated subexpressions under the last two binders.

    K = Πp:P U.Πu:(T → σ x p). α Q₀(V,w)
    V = p (d x) (P U) p (σ (d x) p) (l p (u a))
    w = c p (u a) .

Here u a has type σ x p, l p (u a) has type σ (d x) p, and w has exactly the required assignment V. Thus K has sort e without access to the concealed types. Form Δ as in test five. In the open handler its actual specialized K is inhabited by

    λp:P U.λu:(M → σ x p). o Q₀(V′,c p (u y)) ,

where V′ uses y for a. Now supply p = Δ and u = λr:M.r. Both inputs are well typed with no y or c. The second input has domain M itself, the specific type detected by test six. The resulting assignment reduces to

    α Q₀(Δ (d x) (P U) Δ (σ (d x) Δ) (l Δ y), c Δ y) .

Here **every** reduct retains c Δ′ y for some Δ ↠ Δ′. Thus even an identity that does not use the actual handler y can invalidate the conclusion without the input restriction. The identity is at the specialized type, not at the generic T. The full calculation works in the open scope of x,y,l,c. In particular the failure of general commutation is present before any concrete iteration.

The continuation stops short. At the concrete indices of test five, the value c Δ y still has to receive the two shifted arguments and then a predicate and a map at the next type. Its mere occurrence inside a lambda does not enforce those applications. At the open scope it is neutral at c, with a return reducing to a product. The construction proves neither the assignment bound of test four for a recurrent family nor that a conversion equates the two required domains at a successful display.

## What was checked

These are ordinary proofs. Independent review checked the telescope argument, suggested tests three and four, and checked the exclusion and the identity example. The extension in test five has been clarified to keep Δ in scope. The test six lifting step with two neutral images is particularly sensitive to duplication. It would be wrong to demand the same reduct at each use. Here is an additional kernel check of that step, for **arbitrary** images with no reduct beginning with a lambda. It does not check the typing, the extensions to P or the other tests.

In a common raw variable space keep slots for both open and substituted variables, mapping all unused slots identically. In `Fill σ m n`, each occurrence of variable i of m may independently be replaced by any reduct of σ i. `Avoid σ t` asks that whenever a subterm of t reduces **from** a lifted image, that subterm be the corresponding unchanged variable. In test six this follows from avoidance of y and all reducts of M, since the unchanged variable images can only reduce to themselves. Thus `reflectAvoid` applies to W. In particular this checks the binder offsets even for images with free variables.

From the checkout at `6355f20` with the pinned Lean 4.33.1 environment, pass the block to `lake env lean --stdin` in `formal/`. The output of the axiom check was `[propext, Quot.sound]`.

```lean
import FrontierResearch.ExtraArgument.Fixed.Normal
namespace FrontierResearch
open Tm ExtraArgument.Fixed
universe u
variable {S : Type u} {σ τ p q : Nat → Tm S} {m n t b : Tm S}

inductive Fill : (Nat → Tm S) → Tm S → Tm S → Prop
  | atVar {σ : Nat → Tm S} {i z} : Red (σ i) z → Fill σ (var i) z
  | atSort {σ : Nat → Tm S} {s} : Fill σ (sort s) (sort s)
  | atApp {σ : Nat → Tm S} {f g a c} : Fill σ f g → Fill σ a c → Fill σ (app f a) (app g c)
  | atLam {σ : Nat → Tm S} {A B a c} : Fill σ A B → Fill (lift σ) a c → Fill σ (lam A a) (lam B c)
  | atPi {σ : Nat → Tm S} {A B a c} : Fill σ A B → Fill (lift σ) a c → Fill σ (pi A a) (pi B c)

theorem Fill.rename (h : Fill σ m n) (r : Nat → Nat)
    (e : ∀ i, (σ i).ren r = τ (r i)) : Fill τ (m.ren r) (n.ren r) := by
  have l {s t : Nat → Tm S} {v : Nat → Nat} (a : ∀ i, (s i).ren v = t (v i)) :
      ∀ i, (lift s i).ren (under v) = lift t (under v i) := by
    rintro (_|i)
    · rfl
    · simp only [lift, under, ← a, ren_ren]
  induction h generalizing r τ with
  | atVar w => exact .atVar (e _ ▸ w.ren r)
  | atSort => exact .atSort
  | atApp _ _ i j => exact .atApp (i _ e) (j _ e)
  | atLam _ _ i j => exact .atLam (i _ e) (j _ (l e))
  | atPi _ _ i j => exact .atPi (i _ e) (j _ (l e))

def Match (σ τ p q : Nat → Tm S) := ∀ i,
    (σ i = var i ∧ Fill τ (p i) (q i)) ∨ (∃ j, p i = var j ∧ (σ i).sub q = τ j)

theorem Match.up (e : Match σ τ p q) : Match (lift σ) (lift τ) (lift p) (lift q) := by
  rintro (_|i)
  · exact .inr ⟨0,rfl,rfl⟩
  · rcases e i with ⟨a,h⟩ | ⟨j,a,h⟩
    · exact .inl ⟨by rw [lift,a]; rfl, h.rename Nat.succ (fun _ => rfl)⟩
    · exact .inr ⟨j+1,by rw [lift,a]; rfl, by rw [lift, sub_ren_succ, h]; rfl⟩

theorem Fill.change (h : Fill σ m n) (e : Match σ τ p q) :
    Fill τ (m.sub p) (n.sub q) := by
  induction h generalizing τ p q with
  | @atVar _ i z w =>
    rcases e i with ⟨a,f⟩ | ⟨j,a,f⟩
    · rw [a] at w
      rw [NF.var.frozen w]; exact f
    · rw [sub,a]
      exact .atVar (f ▸ w.sub q)
  | atSort => exact .atSort
  | atApp _ _ i j => exact .atApp (i e) (j e)
  | atLam _ _ i j => exact .atLam (i e) (j e.up)
  | atPi _ _ i j => exact .atPi (i e) (j e.up)

theorem Fill.plug (h : Fill (lift σ) b t) (e : Fill σ m n) :
    Fill σ (b.inst m) (t.inst n) := by
  apply h.change
  rintro (_|i)
  · exact .inl ⟨rfl,e⟩
  · exact .inr ⟨i,rfl,inst_ren_succ _ _⟩

def Safe (σ : Nat → Tm S) := ∀ i {A b}, ¬ Red (σ i) (lam A b)

theorem Safe.up (e : Safe σ) : Safe (lift σ) := by
  rintro (_|i) A b r
  · cases NF.var.frozen r
  · have h := r.sub (single (var 0))
    change Red (((σ i).ren Nat.succ).inst _) (lam _ _) at h
    rw [inst_ren_succ] at h
    exact e i h

theorem Fill.initial (m : Tm S) (σ : Nat → Tm S) : Fill σ m (m.sub σ) := by
  induction m generalizing σ with
  | var => exact .atVar .refl
  | sort => exact .atSort
  | app _ _ i j => exact .atApp (i _) (j _)
  | lam _ _ i j => exact .atLam (i _) (j _)
  | pi _ _ i j => exact .atPi (i _) (j _)

theorem Fill.follow (r : Red n t) (h : Fill σ m n) (e : Safe σ) :
    ∃ z, Red m z ∧ Fill σ z t := by
  induction r generalizing m σ with
  | refl => exact ⟨_,.refl,h⟩
  | trans _ _ i j =>
    obtain ⟨_,u,v⟩ := i h e
    obtain ⟨_,w,a⟩ := j v e
    exact ⟨_,u.trans w,a⟩
  | beta =>
    cases h with
    | atVar r => exact ⟨_,.refl,.atVar (r.trans .beta)⟩
    | atApp f a =>
      cases f with
      | atVar r => exact (e _ r).elim
      | atLam _ b => exact ⟨_,.beta,b.plug a⟩
  | app s t i j =>
    cases h with
    | atVar r => exact ⟨_,.refl,.atVar (r.trans (.app s t))⟩
    | atApp f a =>
      obtain ⟨_,u,v⟩ := i f e
      obtain ⟨_,w,z⟩ := j a e
      exact ⟨_,.app u w,.atApp v z⟩
  | lam s t i j =>
    cases h with
    | atVar r => exact ⟨_,.refl,.atVar (r.trans (.lam s t))⟩
    | atLam f a =>
      obtain ⟨_,u,v⟩ := i f e
      obtain ⟨_,w,z⟩ := j a e.up
      exact ⟨_,.lam u w,.atLam v z⟩
  | pi s t i j =>
    cases h with
    | atVar r => exact ⟨_,.refl,.atVar (r.trans (.pi s t))⟩
    | atPi f a =>
      obtain ⟨_,u,v⟩ := i f e
      obtain ⟨_,w,z⟩ := j a e.up
      exact ⟨_,.pi u w,.atPi v z⟩

def Avoid (σ : Nat → Tm S) (m : Tm S) : Prop :=
  (∀ i, Red (σ i) m → m = var i) ∧
  match m with
  | .app f a => Avoid σ f ∧ Avoid σ a
  | .lam A b | .pi A b => Avoid σ A ∧ Avoid (lift σ) b
  | _ => True

theorem Fill.same (h : Fill σ m n) (a : Avoid σ n) : n = m := by
  induction h with
  | @atVar _ _ z r => cases z <;> exact a.1 _ r
  | atSort => rfl
  | atApp _ _ i j | atLam _ _ i j | atPi _ _ i j =>
    rw [i a.2.1, j a.2.2]

theorem reflectAvoid (e : Safe σ) (r : Red (m.sub σ) t) (a : Avoid σ t) :
    Red m t := by
  obtain ⟨x,f,h⟩ := Fill.follow r (Fill.initial _ _) e
  rwa [h.same a]

#print axioms reflectAvoid
end FrontierResearch
```

## Status and next question

Historical EP remains **open**, including in ★. The printed rule is [refuted](../research/claims/C001.md). The fresh head in tests one to three concentrates the original transport problem into the last available typing of an unchanged application. Tests four to seven expose a different obstruction in trying to force endlessly many such typings. The old dependent return cannot mention the specialized call even after moving a whole class of later inputs, but one type-specific identity defeats that exclusion. Nothing here proves that a failure would have a successful two-branch test, as the paired-binder example warns.

Can the returned application be made to **consume** its shifted map and next continuation, as well as record them, without losing the all-reduct assignment bound in test four?
