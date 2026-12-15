# Sorting the principal assignment

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7736320677) · [Problem](../research/problem.md)

## Route before investigation

In ★ the [raw principal assignment](2026-12-15-closing-with-stable-arguments.md#principal-assignment-before-sorting) computed before checking the sortings lies above every R assignment. Try to sort it by the same calculation recursively, using the first product before every application. Termination at all ordinary inputs would suffice for historical EP in ★ and exclude all successful infinite [two-branch observations](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation). Look first for a control where the exact strategy diverges despite an existing R proof. The reason for concern is a chosen assignment above an erased expression which a real proof never needs to sort. Compare [C018](../research/claims/C018.md), [C020](../research/claims/C020.md), [C040](../research/claims/C040.md), [C089](../research/claims/C089.md) and the [paired binders](2026-12-14-head-test-limit.md). Keep the remaining transfer of sorts explicit. Pivot within eight unsuccessful tests.

## First test. Which assignments would suffice?

Use ★ with e its sole sort. For an ordinary D judgment in an ordinarily valid context compute P(m) by raw recursion on the subject.

* At a variable take its declaration with the appropriate weakening. At a sort or a product return e.
* At λx:A.b return Πx:A.P(b), computing in the extension.
* At f a, weak-head reduce P(f) to its first product Πx:A.B and return **B[a/x] without any further reduction**.

This computation of one assignment always terminates on an ordinary input and gives an ordinary assignment. Indeed at application ordinary uniqueness, confluence and standardization give the product. At abstraction ordinary correctness gives the required sorting. [Every R assignment reduces from this one](2026-12-15-closing-with-stable-arguments.md#principal-assignment-before-sorting), by induction using head factorization. Historical EP implies exact R typing at the principal assignment by sorting each required type using EP, as in the linked argument.

Here is a more ambitious proposal. Check all written children recursively in their actual scopes. At λx:A.b **also check P(b)** in that same extension. Continue with the same prescription, including inside introduced assignments. There is no step from an arbitrary subject to its assignment, only the one specified at abstraction. Call a finite tree answering these requests a finite check. For an ordinary judgment all the generated requests are ordinarily typed.

If every ordinary subject has a finite check then historical EP holds in ★. Given an R-valid context, induction on the check constructs the exact R typing at P(m). At a literal requested sort reduce the assigned type to that sort by ordinary uniqueness. At a product use this observation to sort each field, extending with the sorted domain. At a lambda do the same for the annotation, get the exact principal body assignment by induction, and use the extra child to sort that assignment. At application join only the domain and the argument type. For arbitrary ordinary contexts first apply the result to the declaration sortings in order. For a final ordinary assignment T, join it with P(m), sort T by the same recipe and use the historical final expansion if necessary. This does not say that every R proof has a finite check. For other specifications a separate argument would be needed about the exact input sorts in the formation rules.

### A failed attempt at a loop

If the next stage t of [C018](../research/claims/C018.md#a-loop-with-a-visible-identity) is placed under an identity λx:t.x, the extra request is t. It does not expose t's first product. If instead one applies x in that body, the open operator would already need a product exposure at the parameter t:e. A variable t will not do. This is the [direct call difficulty](../research/claims/C040.md). A successful control below uses a different operation. It stores an application **inside an erasable part of the assignment**. Sorting the unreduced assignment inspects a new lambda there. Its body is the next application.

## Second test. Force four successive requests

The following construction is in ★. All displayed names stand for PTS syntax. Use fresh binders and write A → B for a product with unused variable. Let

    Q = e → e                 M = Q → e               R₀ = λu:Q.e
    G = ΠF:M.Πu:Q.F u         g:G
    tag(b) = g R₀ (λd:e.b)    D(b) = R₀ (λd:e.b) .

If b has R type e then so does tag(b), by applying g and reducing the assigned D(b) to e. The d is unused. But P(tag(b)) is **literally D(b)**, so the proposed check on that type must check P(b) under d. Raw assignments commute with weakening. This last statement follows by induction on the ordinary subject since substitution and first product exposure commute with weakening.

We modify [C018](../research/claims/C018.md#a-loop-with-a-visible-identity) by giving each return a continuation, a function accepting its result. Write pwr A = A → e and N A = pwr (pwr A). Use U, τ, σ, d₀ and plus from C018. For clarity d₀ is its d, unrelated to a dummy binder.

    U = ΠX:e.(N X → X) → N X
    τ = λt:N U.λX:e.λf:N X → X.λp:pwr X.t (λx:U.p (f (x X f)))
    σ x = x U τ                       d₀ x = τ (σ x)
    p⁺ = λx:U.p (d₀ x)                step c = λp:pwr U.c p⁺

The plus operation on any expression is the one displayed, with weakening. The new definitions are

    J p = Πx:U.σ x p → N (p x)        Ω = τ (λp:pwr U.J p)
    E x = Πp:pwr U.σ x p → N (p (d₀ x))
    Δ = λx:U.E x → e

    K(x,c) = λz:Δ x.tag(z c)
    L(x,y) = λc:E x.tag(c Δ y K(d₀ x,step c))
    C₀ = λp:pwr U.λh:J p.λk:pwr (p Ω).tag(h Ω h⁺ k)
    H₀ = λx:U.λy:σ x Δ.λk:pwr (Δ x).tag(k L(x,y))

    Cᵢ₊₁ = step Cᵢ          Hᵢ₊₁ = Hᵢ⁺          Xᵢ = d₀ⁱ Ω
    Bᵢ = Cᵢ Δ Hᵢ K(Xᵢ,Cᵢ₊₁) .

The use of N in J and E is essential. In the original computation c Δ y needs a further argument at a product exposed by Δ. With the new declarations the continuation argument is already expected before Δ is substituted. In particular the last result of C₀ and H₀ can be given the literal assignment e.

### Checking the initial expression in R

The equations σ (d₀ x) p ≡ σ x p⁺ and σ Ω p ≡ J (p⁺) follow by the old contractions with the new J. The base formations use just e:e and (e,e,e). We use ordinary conversion of assignments only to know that the two domains of an R application can be joined, retaining the codomain unchanged.

* For h:J p, h⁺ has an R assignment convertible to σ Ω p. Its body assignment is the open arrow of J p instantiated by d₀ x, with an exact R sorting by substitution. Thus h Ω h⁺ takes k and returns e. This gives C₀ the R assignment CT = Πp:pwr U.J p → N (p Ω).
* For c:E x, step c has an R assignment convertible to E (d₀ x). Instantiate the open arrow of E x at p⁺, with an exact R sorting again. Now c Δ y takes K(d₀ x,step c) because z at Δ (d₀ x) accepts step c. The application z (step c) has literal assignment e. Thus L(x,y) has R assignment E x → e, convertible to Δ x. Applying k to it gives e. Introduce the three lambdas of H₀ at HT = Πx:U.σ x Δ → N (Δ x).
* HT converts to J Δ. The same arrow calculation gives step C₀ a type converting to E Ω using σ Ω p ≡ J (p⁺). Thus the continuation K(Ω,C₁) is accepted. This gives B₀:e and λd:e.B₀:Q by R. All uses of tag reduce their assigned D to e before any enclosing introduction requiring the simpler type.

### Why the extra requests cannot finish

Use the raw calculation on these same subjects in g:G. For every i, the following are literal equalities up to the weakenings by unused d binders. Here P on terms with extra arguments uses those very arguments.

    P(Cᵢ p h k) = D(h Ω h⁺ k)
    P(Hᵢ x y k) = D(k L(d₀ⁱ x,y))
    P(K(x,c) l) = D(l c)
    P(L(x,y) c) = D(c Δ y K(d₀ x,step c))

At index zero these follow by the literal products supplied by the lambda rule in the raw calculation. None of the displayed applications consumes the D **after** it appears. For Cᵢ₊₁ the new first lambda gives P(Cᵢ p⁺) in its body, still a literal product over the last two arguments. The final D for Cᵢ did not use p. For Hᵢ₊₁ the same reasoning changes just the first input to d₀ x. These assertions about the shape of the assigned products can equivalently be proved before application, with formal variables in the product fields. The formula for a saturated call then follows by instantiating those products in order.

Write Kᵢ = K(Xᵢ,Cᵢ₊₁). Starting with a request to check P(Bᵢ), each successive request below is a descendant of the preceding one through the literal D and the dummy lambda it contains.

    P(Cᵢ Δ Hᵢ Kᵢ)
    P(Hᵢ Ω Hᵢ₊₁ Kᵢ)
    P(Kᵢ L(Xᵢ,Hᵢ₊₁))
    P(L(Xᵢ,Hᵢ₊₁) Cᵢ₊₁)
    P(Cᵢ₊₁ Δ Hᵢ₊₁ Kᵢ₊₁) .

This gives an infinite branch from λd:e.B₀, with well-typed requests by the first test. No equality between stages is asserted. The new calculation is different from reducing B₀ as a subject. In fact the first call itself can stop at the free variable g after the head contractions.

## Third test. A closed normal term with a normal R assignment

One might hope that it suffices to use this strategy on normal judgments, in particular those of [Six](../research/claims/C103.md). It still fails, even with an exact R typing at the requested normal assignment.

Use the same G, Q, M, R₀ and operations of the second test. Add one parameter v at the normal form V of

    ΠF:M.Πc:CT.Πh:HT.F (λd:e.c Δ h K(Ω,step c)) .

The last dummy is unused and the occurrence of g in K is the ambient variable. The operator HT in the code below is J Δ, definitionally convertible to the HT above. Write C,H for the normal forms of C₀,H₀. Take

    whole = λg:G.λv:V.λd:e.v R₀ C H            : Πg:G.Πv:V.Q .

The actual R typing and normality are checked below. No R subject reduction at normalization is being assumed. Only these finite parts were normalized. There is no normalization of a specialized call Bᵢ in the construction.

### The same dependency survives

Here is a check of the literal syntax needed from normalization. Write δ,O for the normalized Δ,Ω and replace d₀ x in the definition of plus on an open variable x by its normal form

    d₁(x) = λX:e.λf:N X → X.λp:pwr X. σ x (λw:U.p (f (w X f))) .

Denote these normal operations by plus and step in this paragraph. In particular step c on an open c is λp:pwr U.c (λx:U.p (d₁(x))). After specializing c, **keep this expression as it stands**. The three-argument body of C is still tag(h O h⁺ k). In H it is tag(k L(x,y)), where L still has a one-argument body tag(c δ y K′), and the continuation K′ still has body tag(z (step c)). Only its annotation depends on x. The initial continuation in V has the same body with c free before supply. In particular no reduction of R₀ is possible while it is an operand of g. These facts follow also directly from the recursion clean below. The outside constructors at the displayed variable heads are preserved. The transformations of the two plus expressions in V and H are identical, since d₀ on a variable reduces to d₁ by one head contraction with normal fields. The occurrences of δ in V and H agree by normalization of the closed Δ. One can ignore **all** differences between the annotations of different K's. In the calculation of P(K l) only the body assignment remains.

The first extra request at the innermost lambda of whole has assignment

    R₀ (λd:e.C δ H K₀)

where K₀ has body tag(z (step C)). Set Cᵢ,Hᵢ as before starting at C,H using the just specified open plus and step templates without any reductions after instantiation. For each i take Kᵢ of the current annotation with body tag(z Cᵢ₊₁). The same four requests of the second test follow, now with δ,O. Indeed the formulas for P(Cᵢ p h k) still drop p and pass h⁺. Those for P(Hᵢ x y k) still pass L with the given y to k, with the changed first argument influencing only annotations within L. Applying that L to Cᵢ₊₁ produces the next K with body tag(z Cᵢ₊₂). This supplies the induction with no comparison of the annotations needed. Thus **no finite check exists**, even though the term and its assigned type are closed and normal. Its only computational problem here is the choice to inspect unreduced assignments.

### Focused kernel test

At local base `3dddd1c`, in `formal`, run `lake env lean --stdin` with one thread, Lean 4.33.1. The following input passed. The axiom report for good lists only propext and Quot.sound. The normality test is the explicit structural Boolean below, scanning both fields of each binder and rejecting any applied lambda. Its return value on whole is kernel checked. The requested assignment has the same annotations and a normal final Q. The R proposition is checked independently of the intended diagram by [Certify.sound](../formal/FrontierResearch/Certify.lean) on the indicated parts and one explicit assignment reduction before introducing the enclosing lambda. The calculation never calls the checker on the full lambda with its unreduced body assignment. The infinite branch is an informal proof. The auxiliary numbers 48 and 56 are construction and checking bounds for positive finite data only.

```lean
import FrontierResearch.Certify
namespace FrontierResearch.PrincipalTest
open Tm Loop Regular
open Delay (P)
def N (A : Term) := pow (pow A)
def J (p : Term) :=
  pi U (arr (app (sigma (var 0)) (p.ren Nat.succ)) (N (app (p.ren Nat.succ) (var 0))))
def om : Term := app tau (lam (pow U) (J (var 0)))
def E (x : Term) :=
  pi (pow U) (arr (app (sigma (x.ren Nat.succ)) (var 0))
    (N (app (var 0) (shift (x.ren Nat.succ)))))
def Dg : Term := lam U (arr (E (var 0)) s)
def Q := arr s s
def M := arr Q s
def erase := lam Q s
def G := pi M (pi Q (app (var 1) (var 0)))
def tag (i : Nat) (b : Term) := app (app (var i) erase) (lam s (b.ren Nat.succ))
def tri (f a b c : Term) := app (app (app f a) b) c
def K (i : Nat) (x f : Term) :=
  lam (app Dg x) (tag (i+1) (app (var 0) (f.ren Nat.succ)))
def C0 :=
  lam (pow U) (lam (J (var 0)) (lam (pow (app (var 1) om))
    (tag 3 (tri (var 1) om (plus (var 1)) (var 0)))))
def L :=
  lam (E (var 2)) (tag 4 (tri (var 0) Dg (var 2)
    (K 4 (shift (var 3)) (step (var 0)))))
def H0 :=
  lam U (lam (app (sigma (var 0)) Dg) (lam (pow (app Dg (var 1)))
    (tag 3 (app (var 0) L))))
def CT := pi (pow U) (arr (J (var 0)) (N (app (var 0) om)))
def HT := J Dg
def clean : Nat → Term → Term
 | 0,t => t
 | n+1,app f a => match clean n f with
   | lam _ b => clean n (b.inst a)
   | f' => app f' (clean n a)
 | n+1,pi a b => pi (clean n a) (clean n b)
 | n+1,lam a b => lam (clean n a) (clean n b)
 | _+1,t => t
def normal : Term → Bool
 | app (lam _ _) _ => false
 | app f a | pi f a | lam f a => normal f && normal a
 | _ => true
def V := clean 48 (pi M (pi CT (pi HT (app (var 2)
  (lam s ((tri (var 1) Dg (var 0) (K 3 om (step (var 1)))).ren Nat.succ))))))
def test := tri (var 0) erase ((clean 48 C0).ren Nat.succ) ((clean 48 H0).ren Nat.succ)
def W := lam s (test.ren Nat.succ)
def whole := lam G (lam V W)
theorem get {Γ : List Term} {m : Term} {n : Nat} (v : Valid P .only Γ)
    (w : (match Certify.check n Γ m with
      | some (app (lam _ (sort _)) _) => true
      | _ => false) = true) : R P Γ m s := by
  cases e : Certify.check n Γ m with
  | none => rw [e] at w; contradiction
  | some T =>
    have d := Certify.sound v e
    rw [e] at w
    cases T with
    | app f a =>
      cases f with
      | lam A b =>
        cases b with
        | sort t => cases t; exact .reduce rfl d Red.beta
        | _ => contradiction
      | _ => contradiction
    | _ => contradiction

theorem good : normal whole = true ∧ R P [] whole (pi G (pi V Q)) := by
  have o : Valid P .only [] := ⟨fun h => .ax h, fun h => by cases h⟩
  have g : R P [] G s := Certify.certificate (k := 24) (by rfl)
  have v : R P [G] V s := Certify.sound (k := 56) (o.extend g) (by rfl)
  have a := (o.extend g).extend v
  have b : R P [V,G] test s := get (n := 56) a (by rfl)
  have x : R P [V,G] s s := a.sorts trivial
  have q : R P [V,G] Q s := .prod x (.wk x x) trivial
  have y : R P [G] (pi V Q) s := .prod v q trivial
  exact ⟨by rfl, .abs (.abs (.abs (.wk b x) q) y) (.prod (u := ()) g y trivial)⟩
#print axioms good
end FrontierResearch.PrincipalTest
```

## Fourth test. How far down can a proof have to go?

One can let the checker choose reducts, even simplifying the subject of the next request as far as it likes, and allow arbitrarily much weak-head evaluation of the assigned type. A uniform bound on parallel rounds **inside** the assigned type still fails.

Use the [directed distance](2026-12-15-bounds-under-substitution.md#first-test-measure-the-two-directions-separately) δ(T,Y), the least i such that Y reduces to the i-th complete development of T. It is at most i if T reaches Y in i parallel steps. In an actual R introduction of λd:e.b consider the assignment Y of b used in the product premise. Measure δ(P(b),Y) in the actual context of that introduction.

**Claim.** For every n ≥ 0 there is a closed R-typed lambda such that *every* R derivation at *any* assignment of *any reduct* contains one of these introductions with δ(P(b),Y) = n+1. At the forced introduction the principal type already has a variable head. There is also an open version in an R-valid context where the same is true of **every R-typed reduct** of the subject. This measures a choice of assignment within a proof, different from the number of visits to result types in [C020](../research/claims/C020.md).

### Construction

Use j:e → e and let A = j e. Change the second test as follows, without changing U, τ, σ, d₀ or p⁺. In the following formulas use exactly n initial arguments e, possibly none.

    Q = e → A                 M = e → … → e → Q → e
    R₀ = λx₁:e. … λxₙ:e. λu:Q.e
    G = ΠF:M.Πu:Q.j (F e … e u)
    tag(b) = g R₀ (λd:e.b)    D(b) = j (R₀ e … e (λd:e.b))
    N′ T = (T → A) → A

Use g:G. In J, E replace N by N′, in Δ replace E x → e by E x → A, and in the annotations of k in C₀ and H₀ replace pwr T by T → A. Recompute Ω and the stages with these changes. No other operations change. In particular N in the definition of U remains the original N.

Take the open subject λd:e.B₀ and close it by abstracting j and then g in declaration order, with j outermost. The second test still proves the R typing. More explicitly N′ T has sort e for T:e. The two equations for σ still hold, since they only use the external form of Ω. The results at h Ω h⁺ k, k L, c Δ y K and z (step c) now have assignment A. For the last, expose Δ (d₀ x) first. The new tag receives the lambda at Q and returns D(b) reducing to A. In the two uses of open arrows for h⁺ and step, substitution in the R sorting now gives the arrow with N′. Thus CT and HT with N′ give the required introductions and step C₀ still matches E Ω. All the required final products are formed using A:e. The open lambda receives assignment Q.

### A fact about partial contractions

We will need more than the deterministic calculations of the second test. In syntax under the fixed j,g use the following grammar indexed by a number of remaining arguments.

* tag(b) has index zero, with arbitrary b independent of the fresh dummy d.
* If t has index l under x then λx:T.t has index l+1.
* If f has index l+1 then f a has index l for any a.

The terms in arbitrary fields need not themselves be in the grammar. Use fresh names throughout and keep the two ambient variables fixed. Compute an expression out(t) consisting of l lambdas ending in a tag. Preserve each lambda. At application strip the leading lambda of out(f) and substitute the argument, without computing inside that argument, annotations or tag contents. At a tag return the tag unchanged. These instructions have disjoint cases since a spine headed by g enters only at the tag. Induction shows that t reduces to out(t), and both membership and the calculation commute with substitution of arbitrary terms for local variables. All the substituted occurrences are in arbitrary fields of the grammar.

Every reduct t′ of t still has index l. The earlier out(t) reduces to out(t′) by reductions **only in the annotations and the final payload b**. Indeed a beta step for a displayed application gives equality of the two outputs by the substitution observation. A step inside a function is transported through stripping its first output lambda and substituting the operand. Steps in its discarded annotation vanish. A step in an operand is repeated in all used copies. A step inside a lambda or a tag is immediate, since the fixed R₀ and e in the tag are normal. This proves the result by induction for one step and hence for a sequence.

For an ordinarily typed t in the grammar, compute P(t) by replacing all l outer lambdas of out(t) by products with the same annotations and replacing the final tag(b) by D(b). This follows on the grammar. At an application the first product is literal and the replacement commutes with the same substitution. At the base use the declaration of g, including its prescribed weakening. The calculation needs no subject reduction for R.

### Lower bound

Write S₀,S₁,… for the calls inside P in the four-line cycle of the second test, starting at B₀. Thus S₄ᵢ = Bᵢ, with the changes just made. Each has index zero. The same stripping of binders as in that calculation gives

    out(Sₘ) = tag(Sₘ₊₁).

Indeed Cᵢ and Hᵢ have index three, since step and plus each supply one argument and add back one lambda. K and L have index one. It follows that for **any** Sₘ ↠ b, the raw assignment under the ambient declarations, whenever defined on this ordinary input, is D(b′) for some Sₘ₊₁ ↠ b′. The equations persist over unused fresh binders.

In D(b′) the internal application of R₀ can consume just one of the n+1 arguments per complete development until the dummy lambda has been erased. This is because only the innermost application along that spine has a literal lambda operator. For 0 ≤ i ≤ n, the i-th development still has a final operand λd:e.c with b′ ↠ c.

Consider a finite R derivation at any reduct of the open subject. Enter the actual introduction of its lambda, ignoring trailing reductions and weakenings. More generally suppose we have reached an introduction with body b below Sₘ. By [principality](2026-12-15-closing-with-stable-arguments.md#principal-assignment-before-sorting),

    D(b′) = P(b) ↠ Y .

If δ(P(b),Y) ≤ n then Y still has the final operand λd:e.c′ in the argument of j, with b′ ↠ c′. Indeed every reduct is either of this form after consuming some initial arguments, or has completed the erasure at j e, from which no development with this operand can be reached. The product formation subtree for the introduction has to type Y as a subject, hence has to type this very lambda. Descend through formation and application premises to its introduction. The new body is below Sₘ₊₁. All the introductions visited retain g with its actual declaration, because the body in the grammar contains g and no rule changes an older declaration. Extra weakenings can just be skipped, with bound names chosen afresh. The same descent begins inside any proof for the closed subject. It also works at reducts of the closed subject since the two closing annotations are normal.

Each descent is to a strict subtree. In fact one may descend whenever the final operand is still present. Thus some visited introduction has Y literally j e, at distance exactly n+1. This also rules out an abstract finite check in which, at each such request, one independently chooses **any** assignment between the principal one and its n-th development, and may reduce the newly selected body before starting again. In the abstract check the selected operand must still be visited. A rule that first allows arbitrary *additional* development of the whole assigned type is outside this bound. Arbitrary head evaluation of D(b′) does nothing.

## Fifth test. Can the final operand be made permanent?

Here is an obstruction in **arbitrary PTSs**. Allow unboundedly many local binders. Let

    Lᵢ = λxᵢ:Aᵢ.bᵢ      bᵢ ⇝ vᵢ aᵢ₁ … aᵢₖ Lᵢ₊₁ … ,

where ⇝ is weak-head evaluation, vᵢ is a variable, k may change with i and the dots after Lᵢ₊₁ are arbitrary further operands. Each next L is the literal operand at the indicated position of the obtained head form. Start at an ordinarily typed L₀. Each body is ordinarily typed in its actual context, extending by one more binder at each step. Choose any ordinary assignment Yᵢ of bᵢ there.

One way of forcing a new introduction is to require that every reduct of Yᵢ contain as a subterm a reduct of Lᵢ₊₁, possibly weakened further, preserving the identities of its free variables. For the obstruction below we need only the weaker condition that every reduct of Yᵢ has a **further** reduct with this subterm. This weaker condition need not force any actual introduction.

**Necessary dependency.** At every i either vᵢ₊₂ is xᵢ₊₁ or xᵢ₊₂, or it is unavoidable in at least one of

* the declaration type of vᵢ,
* one of the operands aᵢ₁,…,aᵢₖ **before** the selected lambda.

Here unavoidable means free in every reduct of that one expression. The two exceptions are the new binders of the next two bodies. No hypothesis is needed on later operands.

**Proof.** The actual head form at i can be typed by ordinary subject reduction. Invert at the selected application. Its domain Q is obtained up to conversion by starting from the declaration of vᵢ, taking product exposures, instantiating with the preceding operands in turn, then taking the next product domain. This uses variable generation, application generation, confluence and product injectivity. In particular the same procedure started with any independently reduced declaration and preceding operands works up to conversion. Each required product is still available and its fields are convertible to the old ones.

The lambda Lᵢ₊₁ was typed at Q up to conversion. Expose Q as a product and take its codomain B with the binder named xᵢ₊₁. Abstraction generation gives an ordinary assignment of bᵢ₊₁ convertible to B. It is convertible to Yᵢ₊₁ even without functionality of the specification. Indeed bᵢ₊₁ has a variable head form. Reduce both typings to that form. At a variable the declaration fixes the assigned type up to conversion and at each application the same argument is supplied to convertible product codomains. This proves the comparison.

Suppose the head is neither of those two exceptions. Every reduct of bᵢ₊₂ contains vᵢ₊₂ free by confluence with its head form. Consequently that variable occurs free in every reduct of Lᵢ₊₂. Every reduct of Yᵢ₊₁ has that free occurrence, since by the assumed retention some further reduct has it and reduction does not introduce new free variables. Hence so does every reduct of B by confluence. If each listed input at i had some reduct omitting the variable, take those reducts independently before computing B. The computation could not introduce the variable, a contradiction. The excluded xᵢ₊₁ could have been bound at the product of Q opened to obtain B. The excluded xᵢ₊₂ could be bound at Lᵢ₊₂ itself.

**Consequence.** In a finite initial context, order all variables by declaration, including all successive binders. On each parity of indices an infinite chain must infinitely often either use one of the new heads or have a preceding operand at i in which the head two stages later is unavoidable and is at least as late as vᵢ. Otherwise the indices of the heads in declaration order eventually decrease by two-stage moves, which is impossible. The declaration type alone can contribute only older names. The argument works for each initial context independently of its length.

In the fourth test all heads vᵢ are g and the only preceding operand is the fixed eraser depending only on j. Neither it nor the declaration of g contains g. Thus one cannot keep this pattern of actual calls and force the repeated request by retaining that lambda in every reduct of the assignment, **even by changing the return family in the declaration**. The same reasoning permits different ambient heads and completely different advancing bodies. It does not forbid a later sorting request arising somewhere else.

There is a direct distinction from the [two-branch test](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation). Its direct body h a, and the weak-head result h a of its wrapped body, use precisely the head bound at the current lambda. Its next lambda is also sought in an assigned type without requiring it to have appeared as a literal operand in the evaluated body. The old [paired-binder countertest](2026-12-14-head-test-limit.md) likewise prevents treating that display as necessary for every loss.

## Sixth test. Do all the calls just return to the same term?

There is a separate constraint on using a fixed result for the computation of test four. **No two calls S₄ᵢ₊ᵣ and S₄ⱼ₊ᵣ for i ≠ j are convertible**, for any fixed phase r from 0 to 3. Work in one common context, dropping unused dummy binders.

First the types E Xᵢ are pairwise inconvertible. Under the first binder p:pwr U, project the next domain σ Xᵢ p. By the two σ equations it converts to J applied to the (i+1)-fold plus of p. Its first arrow domain under x:U is then

    σ x (λw:U.p (Dᵢ₊₁(w))) ,

where Dₗ(w) is the normal form of d₀ iterated l times on w from the [normal parameters calculation](2026-12-14-product-depth.md#normal-parameters). This part only involves the unchanged U and τ. For clarity, D₀(w) = w and Dₗ₊₁(w) is

    λX:e.λf:N X → X.λp:pwr X. σ w (λz:U.p (f Kₗ(z,X,f))) ,

where Kₗ is Dₗ(z) X f with the first two lambdas consumed for l > 0. These formulas follow by pushing a d₀ through σ to the predicate in its argument, using d₀ iterated l times on d₀ w for the inductive step. They are normal because K₀ is neutral and for l > 0 the two replacements in the body just rename variables. The number of nested occurrences of σ along the indicated argument increases strictly (one new σ, with the old ones retained in Kₗ). Thus the projected normal forms are distinct. The types Δ Xᵢ are likewise pairwise inconvertible, by their domains.

If two calls had a common reduct, strip as many completed tags from this finite reduct as possible. At each completed tag the common payload is a reduct of both next calls. This follows from out in test four, since a term of index zero with head g is already a tag. The last common expression is a reduct of two same-phase calls with indices still different. It has not reached g at the head.

Inspect this incomplete computation. In phases 0 and 1 its last operand is still a reduct of Kᵢ on one side and Kⱼ on the other, with the updated indices. Indeed the last root contraction produces a tag immediately. To check this even with internal reductions, in the grammar calculation every lambda of index one on the computed path has a literal tag body. This holds initially at the innermost lambda of C₀ and H₀ and at K and L. The extra wrappers of step and plus have index three. The property is preserved by substitution in arbitrary fields and reduction of the displayed grammar, since the literal tag cannot lose its head. So when the operator finally becomes a lambda of index one, its application at the last operand returns a tag. The retained operands Kᵢ,Kⱼ would identify their annotations Δ Xᵢ,Δ Xⱼ. In phase 2 the operator is still a reduct of Kᵢ or Kⱼ, giving the same contradiction. In phase 3 it is a reduct of the corresponding L, identifying E Xᵢ and E Xⱼ instead. This exhausts the possibilities.

Consequently putting the next suspended call in a **fixed rigid position** in a common result type cannot work either. For example if the result types for two same-phase calls both reach a fixed variable head with that suspension as the last operand, then convertibility of the results identifies the next calls by confluence and projection. Even after changing the earlier inputs, the same separation proof works as long as the completed tags have the same final operand pattern and the indicated annotations still separate the unfinished calls. There is no assertion here about arbitrary terms with the same infinite head observations.

## Outcome and the next test

Historical EP is **open**. The first-product principal calculation really can generate infinitely many successive requests in a closed normal R example, and test four rules out a uniform internal development bound even in actual proofs. The successful kernel test covers the positive normal example in test three. The infinite calculation, the family indexed by n and both exclusions are informal arguments. Independent review examined these separately, including the normal templates, arbitrary reductions in the grammar, the nonfunctional comparison and the last operands before completing a tag. Tests four and five incorporate the sharper exact distance and the weaker retention hypothesis from review. No change to a registered claim is needed. The [printed rule](../research/claims/C001.md) remains refuted.

The next concrete question in ★ uses an earlier input which can mention the very same head. Take

    j : ΠT:e.(e → T) → e
    g : ΠT:e.Πu:(e → T).j T u .

Can ordinary calls bᵢ evaluate to g Tᵢ₊₁ (λd:e.bᵢ₊₁) so that the assignments of **every reduct** of bᵢ are forced in R to retain the next suspended call? In particular Tᵢ₊₁ must convert to j Tᵢ₊₂ (λd:e.bᵢ₊₂) with the appropriate scopes. This is the part that an untyped loop diagram misses. An affirmative example with literal retention as in the descent of test four would yield an ordinary lambda with no R typing. Mere convertibility is insufficient. Even exclusion of this entire form would leave the original [dependent-domain transport](2026-12-15-actual-applications.md#outcome-and-next-question) and [normal supplies](../research/claims/C089.md) to settle.
