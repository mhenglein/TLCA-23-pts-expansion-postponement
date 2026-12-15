# Closing with arguments whose typings can be recovered

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7735683545) · [Problem](../research/problem.md)

**Result.** [The sixth test](#sixth-test-one-substitution-for-all-judgments) closes any R-valid telescope of application trees while preserving and reflecting handling at every ordinary judgment. The [seventh](#seventh-test-can-exact-replies-be-required-on-all-declarations) gives a conditional obstruction to the stronger exact replies used in the construction. [The eighth](#eighth-test-comparing-assignments-in-place-of-equality) resolves that example by comparison of assignments. Historical EP is open.

## Route through the problem

The [previous reflection proof](2026-12-15-following-an-eta-expansion.md#eighth-test-undo-the-substitution-of-a-closed-expression-for-a-variable) keeps existence of a typing in both directions. Preserving [handling](../research/claims/C037.md#1-the-tests) in the forward direction already fails on a variable if historical EP fails. Indeed the old closed image of x:T stores T as a visible operand. A reduct of T can lack all sorted reducts, even starting with a closed R sorting by [C096](../research/claims/C096.md).

Try to remove that obstacle. First check cofinality of the divergent head independently. Then hide a type in the assignment of an application instead of writing it in an argument. To handle the dependent declarations of [C089](../research/claims/C089.md), try to store the exact open declaration, with the bound on every assignment of every reduct needed for reflection. Test on [the two-branch calculation](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation), the [paired binders](2026-12-14-head-test-limit.md) and permanent loss at a specialization of a normal expression. Even a successful closure still requires a global argument proving the needed typing after closing. Look for a direct transfer, check against [Six](../research/claims/C103.md) and [C092](../research/claims/C092.md), then pivot within eight unsuccessful tests.

Use ordinary D, reduction-only R and full compatible β reduction ↠, including zero steps and reductions in annotations. Unless indicated otherwise assume e:e and rules (s,e,e) and (e,s,e) for each sort s. Use Ω⁺ for universal historical EP and ★ separately for its own EP. Do not change the direction of the [historical last rule](../research/claims/C001.md).

## First test. The closed head

Take [the previous J₀ and O](2026-12-15-following-an-eta-expansion.md#the-assignment-after-two-operands), so

    S = ΠT:e.T               J₀ : S               O = J₀ S : S

in R, with infinite weak-head computations. For each reduct of O some further reduct has R assignment **exactly S**.

Here are details of cofinality. Use the [normal parameters and the two normal operators](2026-12-14-product-depth.md#normal-parameters) with e for ★. Keep U, τ, Dᵢ, Lᵢ, the normal form of Ω, Jᵢ, Eᵢ, Cᵢ and the operation on c (here written step to avoid confusion with S). Make just these changes.

    Qᵢ = λx:U.Eᵢ(x) → S            δ = Q₀
    Hᵢ = λx:U.λy:σ x Qᵢ.λc:Eᵢ(x).c δ y (step c)
    Mᵢ = Cᵢ δ Hᵢ Cᵢ₊₁

In particular this is **deletion** of the frame operation in the old Hᵢ. The new target S is a closed normal type of R sort e. The calculations for Cᵢ and for step c do not mention the result type. The function c δ y still has an assignment convertible to Eᵢ₊₁(x) → S. Here the codomain can be kept literally S, since the assignment of c at lookup is Eᵢ(x), the application uses the unchanged consequent and contracting δ exposes exactly this constant S in the arrow. Join domains at step c. Thus Hᵢ has an introduction with last body assignment S and product convertible to Jᵢ(δ). Similarly Cᵢ δ Hᵢ exposes an arrow into S with domain convertible to the assignment of Cᵢ₊₁. Hence Mᵢ:S in R. No application in this calculation uses a change of assigned sort.

J₀ reduces to M₀ by normalizing the parameters, including the last step on c₀. As in the [cofinal family proof](2026-12-14-product-depth.md#the-cofinal-family), step Cᵢ ↠ Cᵢ₊₁ and Hᵢ↑ ↠ Hᵢ₊₁ by reducing the annotations. Only Cᵢ δ is a redex of Mᵢ. After a complete development continue at the head to reach Cᵢ₊₁ δ Hᵢ↑ (step Cᵢ₊₁), hence Mᵢ₊₁. By monotonicity each iterated development of M₀ reaches a member of the family. By [cofinality](../research/claims/C006.md) and confluence each reduct of J₀ reaches one too. Since J₀ never reaches a lambda and S is normal, apply each such response to S to get the claimed response for O. This proof carries over from ★ by relabeling the sort. It uses only e:e and (e,e,e).

## Second test. Exact replies for one image

In an R-valid Γ, use the following conditions on a proposed image z of x:T.

1. Γ ⊢R z:T. Every z ↠ u has a further reduct v with Γ ⊢R v:T **without changing T**.
2. The weak-head computation of z is infinite.
3. At every R typing of any reduct of z, the assignment is a reduct of T. Require the same bound under weakening.

Here T need not have an R sorting. To use the image as a substitution assume Γ,x:T,Δ is R-valid. Let ρ replace x by z and leave all other names fixed, also in Δ.

**Lemma.** For each Γ,x:T,Δ ⊢D m:A, handling of A by m is equivalent to handling of Aρ by mρ. In addition the six equivalences of the [reflection proof](2026-12-15-following-an-eta-expansion.md#eighth-test-undo-the-substitution-of-a-closed-expression-for-a-variable) hold.

Indeed conditions 2 and 3 are exactly the properties used for the atom in the reverse direction of that proof. In particular the atom may denote an independently reduced occurrence. Infinite weak-head computation excludes any lambda, sort or product reduct, with any number of operands. Keep the original ordinary typing for the comparison at an application and when inverting the introduction of a lambda. Use the exact initial typing in condition 1 for substitution and context validity. This gives both directions for existence of an R typing, one at a convertible assignment and one at a specified literal sort, with and without a preliminary reduction. It also gives reflection of handling by applying the conclusion at each original reduct and joining assignments.

For forward handling mark the copies of z in the subject, leaving Δρ fixed. Every reduct is an instance of some m′ below m with possibly different reducts of z in the marked places. The projection follows by induction on reductions, since no atom can enable a contraction with its surrounding operands. Join all the copies at a single reduct and use condition 1 to continue to v with exact typing at T. This gives m′[v/x]. A response to m′, however, is in the original context with suffix Δ. Its exact image at v would expect **Δ[v/x]**, not necessarily the available Δρ.

To see the issue precisely, first take Δ empty. Substitute v into the response, whose term lies below m′ and whose type lies below A. This gives a response under Γ with type below Aρ since z ↠ v. For Δ nonempty we also use z ↠ v. Each declaration in Δρ reduces to its version in Δ[v/x], in order with the same variable names. The latter telescope is R-valid by substitution of v. The unchanged variables supply it exactly in Γ,Δρ by lookup and reduction of their assignments. Transport the response along this substitution. This proves the lemma for arbitrary suffixes, even dependent ones.

**Iterate.** Given an R-valid telescope, find such an image of each variable **over its own original prefix**. Eliminate the newest variable first, then continue towards the oldest. Equivalently the final simultaneous images use the earlier ones in order. The lemma applies at every step. There is no need for a separately postulated joint handling property of these dependent images. Every single ordinary judgment in the telescope now has all seven equivalences for the same substitution into the empty context.

## Third test. Hide an entire normal supply

Suppose Z is a normal R-valid telescope with normal E of R sort e. In an arbitrary R-valid Γ let q be a [C089 supply](../research/claims/C089.md#tests) of Z. Its entries are normal, each with an R assignment convertible to the required instance. Put

    P = ΠZ.e → E              z = O P q e .

The last binder is unused in E. P is closed and normal with R sort e. **The three conditions hold at T = E(q)**, even if E(q) has no R-sorted reduct.

In fact any reduct of z is O′ P q e with O ↠ O′. Use the first test to restore the exact S. Apply at P, then use [the C088 spine argument](../research/claims/C088.md#1-a-normal-call) at q, then supply e. This is an exact response with assignment E(q), and works at the start too. The head computation cannot terminate. For the bound, any R assignment of O′ P which is a product reduces from P by the [two-operand proof](2026-12-15-following-an-eta-expansion.md#the-assignment-after-two-operands). More precisely, invert application at P. The previous assigned codomain reduces to the bound variable, so after substituting P a head computation reaches P as its first product. Factor any product reached through this one. Induct on the remaining spine, using application inversion and componentwise reduction of products. This also handles empty Z via the last operand e. No formation of the substituted product is needed.

**Variant.** Use any normal E:e as above and put

    P = ΠZ.E                   z = O P q e .

If E(q) reaches Πr:e.T by weak-head steps with r unused in T, the same conclusion holds at T. When Z is empty use factorization directly at E. Otherwise after q every assignment descends from E(q), so apply factorization before supplying the final e. The exact response uses this same product. One can continue the spine by any finite list of normal operands with R assignments convertible to the respective exposed domains. Continue the assignment bound by taking the **first** product at each step and instantiating its codomain. Existence of these products and the comparison for each operand are required in this last statement.

### Two immediate tests against historical EP

* For every such supply, λd:e.z has an R-typable reduct iff E(q) has an R-sorted reduct, using the first version. In one direction reduce the initial assignment to the sorted one, weaken and introduce. In the other direction the body assignment extracted at introduction reduces from the weakened E(q). Substitute e for d in its sorting to remove the dummy. In particular, for **closed** q this is exactly the [Six test](../research/claims/C103.md#the-equivalences). With arbitrary target it tests EP by C089. The hypothesis on T for using an actual telescope declaration in the second test is absent here.
* One cannot infer that a type with such an image handles its sort by inspecting the image's responses alone. A uniform inference for **closed T of R sort e** would already imply EP. On failure take [C092](../research/claims/C092.md)'s closed M = (λx:H.m) I of R sort e that fails to handle e. It is E(q) for the normal expression E = f x in f:H → e,x:H, with these two normal operands as q. Use the first version again. Thus even an infinite computation admitting exact replies at a fixed R-sorted assignment can pose the entire question of recovering the sorting of that assignment after arbitrary reductions. By the second test the closure of the one-variable context at M nevertheless preserves handling on **every** ordinary judgment there.

The latter example is conditional. It also shows why sorting some assignment of a given image and handling every requested reduction of its assigned type are different tasks.

## Fourth test. The identity for one declaration

We want a normal E with E(q) reaching e → T **literally by head steps** in the third test. For comparison, [normal names](2026-12-15-normal-names-for-declarations.md#third-test-open-normal-inputs-to-a-head-computation) used normal images in ordinary typing and a Six hypothesis to recover R typings later. We will require R assignments on the images from the start. The [unconditional projection](2026-12-15-normal-inputs-for-head-observations.md#first-test-an-exact-supply-inside-a-normal-projection) used only parameters with declarations of sort e. We need parameters of arbitrary sorts for literal normal leaves.

Write N for exact proofs by the common rules with normal subjects, assignments and context throughout. Provide N sortings of the declarations separately. Consider any such Z with a C089 supply q into Γ. For each entry zᵢ:Dᵢ of Z, write Zᵢ for the preceding telescope. Give that entry **its own** closed code

    Kᵢ = ΠZᵢ.Dᵢ → e → Dᵢ
    bᵢ = λZᵢ.λx:Dᵢ.λ_:e.x .

These have N proofs of Kᵢ:e and bᵢ:Kᵢ by the two mixed rules. In particular we do not form a product from Dᵢ to Dᵢ, nor do we quantify over its sort.

Make W by first declaring all pᵢ:Kᵢ, then the wᵢ in order as follows. Give an exact map ρ from Z into W by

    Lᵢ = Dᵢ[ρ on Zᵢ]             wᵢ:Lᵢ
    ρzᵢ = pᵢ (ρZᵢ) wᵢ e .

Here ρZᵢ lists the earlier images. At each stage the neutral images have the precise Lᵢ assignments in N. Thus neutral substitution proves the next declaration sorting, with normality by induction on syntax. Supply W with u consisting of all bᵢ followed by the original q. Then for every i

    Γ ⊢R (ρzᵢ)(u) : Lᵢ(u)             (ρzᵢ)(u) ↠ qᵢ .

Supply bᵢ with the preceding composite images at their exact assignments. Then use qᵢ at its given assignment, joining it with Lᵢ(u) by reducing the domain alone. They compare because Lᵢ(u) ↠ Dᵢ(q). Supply e. The reductions discard all earlier operands, returning qᵢ unchanged. These steps also prove u is a C089 supply. In particular for any X of N sort e in Z,

    C = ΠW.X[ρ]        r = λf:C.f u

are normal. C has N sort e and r has R assignment C → (X[ρ])(u) in Γ. Indeed the codomain has R sort e by the exact map just proved, while f u has precisely that assignment by domain joins. No variables of Γ occur in C. The argument also applies to empty Z.

### Check of the mixed rules and the exact assignment

Question for Lean 4.33.1 at local base `3f5d93a`. Does the code bᵢ have the required assignment, and does it really return the unreduced specialized declaration at any exact prefix with only a convertible assignment for the last argument? In `formal`, with one thread, `lake env lean --stdin` verified the following. The axiom report for recover gives only propext and Quot.sound. The initial test using [Supply.use](../formal/FrontierResearch/NormalTelescopeSupply.lean#L49-L74) checked only normal earlier arguments, as pointed out in review. The version here uses an exact MapTo prefix without normality, as needed for the earlier composite images, and applyConv at the next argument. It does not assert the full projection, delivery, or cofinality theorem in Lean.

```lean
import FrontierResearch.NormalTelescopeCast
namespace FrontierResearch.RecoverPrefix
open Tm Regular NormalTelescope NormalReturn
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Z Γ : List (Tm S)} {e s : S}
  {A T a : Tm S} {σ : Nat → Tm S}

def keep (e : S) (A : Tm S) := lam A (lam (sort e) (var 1))
def tag (e : S) (A : Tm S) := arr A (arr (sort e) A)

theorem typed (r : Rules P e) (x : R P Z A (sort s)) :
    R P Z (keep e A) (tag e A) ∧ R P Z (tag e A) (sort e) := by
  have u : R P (A :: Z) (sort e) (sort e) := (valid x).extend x |>.sorts r.ax
  have w : R P (A :: Z) (arr (sort e) (sh A)) (sort e) :=
    .prod u (.wk (.wk x x) u) (r.left s)
  unfold tag arr
  rw [show (pi (sort e) (sh A)).ren Nat.succ = arr (sort e) (sh A) from
    arrRen (sort e) A Nat.succ]
  exact ⟨.abs (.abs (.wk (.start x) u) w) (.prod x w (r.rule s)),
    .prod x w (r.rule s)⟩

theorem exactFeed {f : Tm S} (q : MapTo P .only Z Γ σ)
    (g : R P Γ f ((prod Z T).sub (skip Z σ))) : R P Γ (feed Z σ f) (T.sub σ) := by
  induction Z generalizing T σ with
  | nil => exact g
  | cons X Z ih =>
    have p : MapTo P .only Z Γ (tail σ) := by
      refine ⟨q.valid, ?_⟩
      intro i A l
      have k := q.vars (.succ l)
      rwa [sub_ren] at k
    have w := ih (T := pi X T) p g
    have d := q.vars (.zero)
    rw [sub_ren] at d
    rw [sub] at w
    have u := Has.app w d
    rwa [finish] at u

theorem recover (r : Rules P e) (z : Tel P Z) (x : R P Z A (sort s))
    (q : MapTo P .only Z Γ σ) (d : R P Γ a T) (c : Conv T (A.sub σ)) :
    R P Γ (app (app (feed Z σ (abs Z (keep e A))) a) (sort e)) (A.sub σ) := by
  obtain ⟨j,k⟩ := typed r x
  have g := exactFeed (T := tag e A) (f := abs Z (keep e A)) q
    (by rw [closed (closeProd r z k)]; exact anywhere (closeAbs r z j k) q.valid)
  rw [tag, arrSub, arrSub] at g
  have h := applyConv g d c
  rw [inst_ren_succ] at h
  have w := Has.app h (q.valid.sorts r.ax)
  rwa [inst_ren_succ] at w
#print axioms recover
end FrontierResearch.RecoverPrefix
```

## Fifth test. Literal delivery with R-typed operands

Here is the precise change to [the delivery proof](2026-12-15-normal-names-for-declarations.md#fourth-test-deliver-an-arbitrary-application-tree-literally). An application tree is a normal term or an application of two application trees. Take an R-valid Γ. We construct a normal telescope Z with N sortings, a C089 supply q in Γ and a normal E of N sort e whose instance reaches Πr:e.T by head steps, for **any nonnormal application tree Γ ⊢R T:s**. No bound on Γ or restriction on its declarations besides R validity is imposed.

### Two operations on normal proofs

Represent Γ initially by adding an entry for each variable in turn at an N representative of its declaration, with that very variable as actual. It has an R assignment convertible to the required one by lookup. For this use the [enriched representation induction](2026-12-15-normal-inputs-for-head-observations.md#third-test-an-unconditional-representation) with the following provisions.

* Extend Z with normal actuals in Γ, each R-typed at a convertible assignment. For an ordinary judgment in Γ with additional locals use the given represented variables for Γ and a normal local telescope Λ over Z for the additional locals. The latter declarations after q need only convert to the given local declarations. The new older parameters go before Λ. Obtain an N subject reducing after q to the ordinary subject and an N assignment converting after q to the ordinary one. A literal assigned sort is kept literal. Require an N sorting of the new assignment unless it is a bare sort with no axiom.
* At a change from N-sorted X to N-sorted Y in Z,Λ with X(q) ≡ Y(q), take X₀ = ΠΛ.e → X and Y₀ = ΠΛ.e → Y. Apply the fourth test at X₀ to get C,r. Extend Z by c:C → Y₀ supplied by r. Its actual assignment compares since (X₀[ρ])(u) ↠ X₀(q). For m:X use

      c (λW.λΛ[ρ].λ_:e.m[ρ]) Λ e .

  This term is neutral with N type Y. It reduces after supply to m(q) by first consuming the arguments, then erasing the composites. The use of Λ here supplies the current variables in order. In particular the representation of Γ itself proceeds by invoking this induction on the ordinary declaration sorting over each already represented prefix.
* The other induction cases are lookup, weakening, axiom, product at the represented fields and lambda changing the body to the represented codomain. At application represent the domain and codomain of the ordinary product in the respective scopes. Change both operands to those types, the function at the whole product. Substitution of the resulting neutral argument gives the N return with its separate N sorting. At conversion represent the new type and change. Use the same change to restore a literal assignment when needed. No bare sort without an axiom needs changing to a sorted type, by confluence and ordinary subject reduction.

There is a **second operation** outside the locals. For X,Y of N sort e in Z with X(q) ≡ Y(q), apply the fourth test to X → X, obtaining C,r. Add c:C → X → Y supplied by r. Set

    J = c (λW.λx:X[ρ].x) .

Then J has N type X → Y. After supply, J(q) v reaches **exactly v** by weak-head steps for every raw v. In the first operation the payload was inside the copied abstraction. Here the payload is a separate operand throughout.

In particular let f:S and a:A be N data with S,A of N sort e. Suppose S(q) converts to an ordinarily sorted Πx:A(q).B with B:e in the open scope. Represent B at e under x:A by the first operation, obtaining B₀. Take Y = Πx:A.B₀[i A x/x], using a generic variable i:ΠX:e.X → X supplied by the closed polymorphic identity, and use the second operation from S to Y. In (J f) a the assignment B₀[i A a/x] stays normal and N-sorted at e by neutral substitution. This represents the required application at a type convertible after supply to B[a(q)/x]. The specialized expression reaches f(q) a(q) by head steps without entering the argument. Keep i among the parameters from the start.

### The application tree

For d:A by R with A ordinarily sorted, use a delivery with assignment interpreting up to conversion to

    K(A,d) = ΠP:(A → e).(Πx:A.P x) → P d .

This means an N expression c with assignment of N sort e as indicated, satisfying c(q) P k ⇝ k d by head steps for any raw P,k. For a normal d represent A by A₀ at its assigned sort, take a parameter v:A₀ supplied by d itself, and use

    λP:(A₀ → e).λk:(Πx:A₀.P x).k v .

This is exactly where we use an R assignment of d. It need not be R-sorted.

To apply a generic function f to the delivered d literally, assume its N assignment of N sort e interprets to Πx:A.B up to conversion, with B:e ordinarily under x:A. Represent λx:A.B at the represented arrow A₀ → e, using the first operation to obtain an N term M at this type. Use c M f with the second operation at each application. These domains have sort e, since the second compares with Πx:A.M(q) x, and the final result type compares with B[d/x]. The head reaches f(q) d.

At an application d = g a invert the R typing up to final type reductions. Thus g:Πx:D.B and a:D by R at the very same domain. The product, D and B have ordinary sortings by ordinary correctness and inversion, and B[a/x] converts to the requested assignment. Obtain both deliveries by induction. Represent D,B at their respective sorts, the latter under the new local, as D₀,B₀, with L = Πx:D₀.B₀. Use

    λh:L.λy:D₀.λP:(B₀[y/x] → e).λk:(Πz:B₀[y/x].P z).k (h y) .

Its N assignment ends in K(B₀[y/x],h y). The open instance uses only variable substitution, and the two outer products use the rules with second input e. Apply to the two deliveries in order by the preceding paragraph. The head computations put the literal g and a into the displayed lambda and return k (g a), never entering g. This proves the construction, allowing any final assignment reductions by comparison.

If T is itself normal, use z = O (e → T) e directly in Γ. The first test and the previous reflection proof give all three conditions. This also works when s lacks an axiom. For the stated delivery theorem T is a nonnormal application tree, hence an application, and s has an axiom. Indeed its unreduced application assignment has an ordinary sorting by formation inversion and ordinary substitution. Subject reduction gives a sorting of the literal s. Deliver T:s, using λv:s.Πr:e.v as generic function. Its assignment is Πv:s.e of sort e. The resulting expression reaches exactly Πr:e.T. Its N assignment interprets to e up to conversion. Change this assignment to the literal e using the second operation, which preserves the head conclusion. This finishes the construction in all cases.

## Sixth test. One substitution for all judgments

**Theorem.** In an R-valid telescope Θ assume each declaration in its open prefix is an application tree. There is a single closed substitution on Θ that preserves and reflects handling at **every** ordinary judgment of Θ. It gives the six additional equivalences of the second test too. There is no restriction on the subjects, assignments or context length. This uses neither Six nor normalization of the declarations.

For a nonnormal declaration T use the fifth test and the variant of the third test. For a normal declaration use the direct construction. Apply the iteration in the second test. Every image is still divergent after supplying the earlier images, since head steps commute with substitution. More generally each declaration can independently be any exact return in the third test or its variant, provided it is R-sorted in its prefix for validity. The resulting actuals need not be normal and we have no C089 claim about them as a normal supply.

This includes a telescope of one declaration with **no normal form**. In ★ take the R-sorted application tree (λZ.E) q reducing to the first stage of [C018](../research/claims/C018.md#a-loop-with-a-visible-identity), obtained by [unconditional representation](2026-12-15-normal-inputs-for-head-observations.md#third-test-an-unconditional-representation). The stage has no normal form by the [nested identity argument](2026-12-15-normal-names-for-declarations.md#two-separations). Confluence gives the assertion. Even a product over e with constant codomain E(q) can be assigned by the third test, using the normal expression e → E in Z. For this additional example to be a declaration one needs a sorting of the product. One can instead use as declaration the product with codomain (λZ.E) q itself. Use the generic expression e → b z₁ … zₙ with b:ΠZ.e supplied by λZ.E and the remaining parameters Z supplied by q. This has exactly the required instance. That declaration has no application tree reduct.

### The head check

For any such closure the [two-branch test](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation) on an ordinarily sorted ready input gives the same success or escape at every finite address as before. In fact the original substitution with O (e → T) e on **arbitrary** R-valid telescopes already has this property. Follow each head computation to the first product under the substitution. The literal pattern

    Πk:Z.k (λh:X.h a)          or          Πk:Z.k (λh:X.(I(Y) h) a)

in its codomain cannot be created by the substitution. A fresh bound head k or h cannot come from a closed image. Nor can the lambda or product nodes or the identity body variable. A supplied term could be an application, but every required application above ends at one of these bound heads or at a lambda, whereas the inserted terms have divergent heads. Thus one gets precisely the old children with the same substitution lifted. Ordinary readiness of the children is as in the original test. This argument concerns the stated **literal** observation, not an observation up to arbitrary reductions in the codomain. In particular it gives no route from failure of sorting to success at even one such inspection. The [paired-binder countertest](2026-12-14-head-test-limit.md) still applies to that proposed converse.

## Seventh test. Can exact replies be required on all declarations?

Here is an obstruction suggested during independent analysis. Use ★ and consider the closed R-sorted type

    T = Πx:e.(λy:e.x) e .

If there exists a closed image z satisfying the three conditions of the second test for this T, **historical EP in ★ fails**. The only strict reduct of T is S = Πx:e.x. This obstruction to exact replies differs from a failure of handling, which only asks for an assignment below T. It does not refute the equivalence of handling under some other closure.

### Principal assignment before sorting

In an ordinarily valid context in ★ give each ordinarily typed m the following raw assignment P(m). Use the declared type at lookup, e for a sort or product and Πx:A.P(b) for λx:A.b, computing the inner assignment in the extension. For f a compute P(f) and expose its first product. Return the unchanged codomain with a supplied.

This is defined and an ordinary assignment by induction. At abstraction ordinary correctness supplies a sorting of the inner assignment. At application ordinary uniqueness up to conversion gives the first product by confluence and standardization. Ordinary subject reduction on the sorting and product injectivity give the needed ordinary typing of a. By inversion **every** R assignment of m is a reduct of P(m). At application use the induction on the function, first-product factorization, substitution and the final assignment reductions. The bound is independent of whether P(m) itself has an R sorting.

If historical EP holds then m:P(m) holds in R. Indeed every ordinarily sorted type in ★ has its exact R sort in the same context. In particular every ordinary context is R-valid by applying this to its declarations. Now use induction on syntax. At introduction sort the written domain and the principal body assignment exactly by EP, then use the body induction. At application take the first product by reducing the function assignment. Join its domain with the principal argument assignment, keeping the codomain unchanged. This proves the assertion. Using EP just on the final ordinary judgment would only give an assignment below P(m).

### A restriction on the origin of one product

Call an expression clean here if it has no subterm of the form

    Πx:A.(λy:B.x) c

with A,B,c arbitrary in the indicated scopes. This is a syntactic pattern, with x referring to the product variable. Every term has a clean reduct by repeatedly contracting the displayed redex, strictly decreasing size. Clean terms are closed under capture-free substitution of clean terms. Indeed in a product retained from the receiving term no outside image can supply its own bound x. So neither the whole codomain nor the applied lambda nor its body x can be newly supplied at this match. This proves closure by induction. Consequently one contraction **outside** all products preserves cleanness. A product newly inspected at an ancestor position would place the contraction inside it.

If m and its context are clean, then P(m) is a sequence of k products followed by a clean remainder, each of the k domains clean, where m can reduce to k leading lambdas. The remainder is allowed to be a product. Induct on m.

* Lookup, sort and product take k = 0. Lambda adds a binder to the body's result.
* At application f a, if the function has k > 0, consume one product. Substitute a into the remaining fields, preserving cleanness in each. Reducing f to k leading lambdas and contracting the application leaves at least k−1 leading lambdas.
* If k = 0 then P(f) itself is clean. Its first product is reached by head steps, all outside products. Its codomain is clean, and remains so after substituting a. Take zero.

In particular when m is divergent in weak head, P(m) is clean.

### Moving the interior steps to the end

Assume an image z exists. Reduce to a clean z₀. Take z₀ ↠ t with R assignment exactly T. Factor this path as

    z₀ ↠ s ↠ t

with the first part outside products and the second part strictly inside products. Indeed a sequence of interior steps preserves the syntax outside outermost products. An ensuing exterior contraction can be performed first at exactly the same position. The residual interior changes are still interior, because contractions outside products can duplicate, discard and instantiate products but cannot remove a product while retaining its contents. At a β contraction the assertion follows by compatibility of reduction with substitution, including all copies in the body and its annotations. Induct on the original path, appending each new interior step or moving the next exterior one before the accumulated interior suffix.

We have P(s) ↠ P(t). More generally this holds for interior reductions of the subject and pointwise interior reductions of its context when both judgments are ordinary. At a variable reduce the declaration. At a lambda use the reduced annotation in the extended context. The sort and product cases are constant. At an application the first product of the new function assignment reduces from the first product of the old one by induction and head factorization. Both the open codomain and the argument move forward. This proves the claim by structural induction, requiring only forward reduction on the **result** of each induction.

Under EP, s:P(s) by R since s is ordinarily typed by subject reduction. The proposed bound and the exact reply force

    T ↠ P(s) ↠ P(t) ↠ T .

But s is clean by the exterior calculation and still has divergent head by confluence and standardization. So P(s) is clean. Neither T nor its sole strict reduct S can be this intermediate expression, a contradiction. Equivalently an image would exhibit an ordinary s whose principal assignment cannot be recovered exactly by R. No such image is supplied here.

## Eighth test. Comparing assignments in place of equality

The obstruction of test seven can be overcome for that T. In general use [C112](../research/claims/C112.md#the-comparison), writing A ⪯ B for Fits. It implies conversion. An answer at A is an R assignment B with A ⪯ B. At a literal sort this gives the exact R sort by confluence and reduction of the assignment.

Suppose Γ,x:T,Δ is R-valid and z satisfies the three conditions of test two **at U**, where

    T ⪯ U       and       U ⪯ T          in Γ .

Then all seven equivalences of test two hold with this z for the declaration x:T. U need not have an R sorting. It has an ordinary sorting by correctness at z:U, or, for a bare sort, by conversion to T and ordinary subject reduction on the sorting of T.

**Forward.** The original z and every exact reply v at U are answers at T. Apply [C112 substitution](../formal/FrontierResearch/ResidualCallSupply.lean) instead of exact substitution, extending successively through Δ at the literal declaration sorts. Thus the suffix is R-valid and all assignments compare by conversion. The unchanged variables still transport the proof from Δ[v/x] to Δ[z/x] by exact substitution. At the end join the obtained assignment to the requested assignment when comparing by conversion or proving handling.

**Backward.** First project into the ordinary context Γ,x:U,Δ. The given ordinary judgment remains valid there by ordinary context conversion. During projection only, allow lookup and sort axioms over an ordinarily valid base without requiring an R validity derivation of that base. Keep all R rules for the constructors, including both formation premises at an abstraction. Such a derivation still implies ordinary typing by induction. In a context with R validity it gives a genuine R derivation. In either case it transports to answers under a map into an R-valid target with answers at the declarations. Indeed the [supply induction](../formal/FrontierResearch/ResidualCallSupply.lean#L26-L54) needs only validity of the **target** in the initial cases. At a product or lambda it obtains the exact domain sorting by transport before extending the target. At a lambda it requests a sorting of the new body assignment using the answer comparison and the transported sorting of the original assignment.

Project exactly as in test two, with the atom now contributing lookup at U followed by assignment reduction. The relaxed base suffices. More explicitly all projection steps use ordinary typing to compare the two domain markings, ordinary correctness of the recovered body assignment to project its sorting, and the explicit formation premises to extend. The projected reduction paths are unchanged. Thus we have a derivation in this presentation in Γ,x:U,Δ with the requisite assignment comparison by conversion or the required literal sort. Finally use the preceding transport of answers to move to Γ,x:T,Δ. The variables themselves work because U ⪯ T weakens to the target and the later declarations are unchanged. Join assignments as in the forward direction. This includes projection from any chosen reduct, so the handling implication follows as in test two. Alternatively when U itself is R-sorted and the changed suffix is R-valid, use test two directly at U and ordinary C112 transport in both directions.

**Example.** The T of test seven and S = Πx:e.x satisfy both comparisons. The direction S ⪯ T follows by reduction. For T ⪯ S apply [codomain transport](../formal/FrontierResearch/ResidualCallCod.lean) to (λy:e.x) e ⪯ x. For its substitution instances keep all pairs (λy:e.a) e,b where y is unused and b ↠ a, with all known comparisons. Interior reductions on the left replace a by a reduct, still reached by b. A root step gives a known comparison by right expansion. At a sorting request invert the application and the introduction and supply e exactly for y. This gives a the requested sort by reducing its assignment, so reduce b to a and continue at the pair with b replaced by a. No product is visible on the left before the root step. This verifies the comparison at arbitrary substitutions. Thus the normal S works for the substitution theorem at T despite the obstruction to exact replies at T itself.

**Limit.** If a reduction from T to its normal form U through R-sorted terms always supplied T ⪯ U, this would imply EP. Indeed choose [C096's successive declarations](../research/claims/C096.md#where-the-bad-step-would-be) on failure. The ordinary identity q has exact R type U = Y → Y, while the open C sorts under h:T and its instance at q has no R-sorted reduct. The proposed comparison would give a literal R sorting of the instance by C112. This obstruction retains the entire arbitrary local suffix. It is a conditional impossibility of that choice of U in general.

## Status and next question

These are informal arguments, with the limited kernel check in test four. Independent review checked the cofinal head, the dependent suffix, the literal delivery, the obstruction suggested by a separate investigator, and both directions of the comparison argument. The exterior calculation in test seven actually needs only absence of a lambda reduct. The head observation in test six also uses divergence to exclude other heads. No failure of historical postponement has been established. The [printed rule](../research/claims/C001.md) remains refuted.

The question left for the global substitution method is whether a declaration with reductions under its own binders admits a divergent image with recoverable typings **up to the two comparisons**, or a weaker condition sufficient for the projection of the actual uses. Requiring exact replies at every written declaration would itself give a counterexample. Conversely the bare fact that the new images handle their assignments cannot certify the sortings of those assignments. In particular the normal instance in test three still needs the original dependent transport argument.
