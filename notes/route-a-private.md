# When a caller needs the recursive type itself

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Search](../experiments/route-a-closure/private.py) · Informal proof sketch. Historical EP remains open.

**Supplying the delayed operation preserves cofinal sorting even at its concrete recursive domain.** This includes calls on lambdas whose annotations must agree with a type rebuilt elsewhere by computation. The [previous test](route-a-supply.md#supplying-a-type-and-its-operation-together) needed a typing with an abstract domain X. Here the caller can see the entire type. It must still type with the operation itself abstract.

Use [D and R](../research/problem.md) in Θ with e:e, r:r and exactly (e,e,e), (e,e,q), (r,q,e). Fix an R-valid Γ containing h:ΠX:e.X. Write ↠ for compatible reduction and ⇝ for weak-head steps stopping at the first constructor. A term *keeps s* if each reduct reaches an R sorting at s in the same context. This is invariant under conversion by confluence. A D sorting at s that fails to keep s gives a reduct with the same D sorting and neither historical ending. By the [cofinal criterion](2026-12-14-cofinal-sort.md), finding such a loss suffices and is necessary for a counterexample.

## Test the caller first

Use the [paired calls](route-a-supply.md#first-try-to-break-it) with the two handler bodies inlined. Write

    D(U) = r→U           K(U) = D(U)→e          Z(U) = λd:r.h U
    Nᵢ = Πk:Tᵢ.Bᵢ k
    Tᵢ ⇝ K(Nᵢ₊₁)         Bᵢ ⇝ λk:K(Nᵢ₊₁). k Z(Nᵢ₊₁).

**Claim.** For any i, T ≡ Tᵢ and Γ,b:T→e ⊢D M:s, if M keeps s there, then M[Bᵢ/b] keeps s in Γ. No normalization assumption on M, T or Γ. This concerns the conversion class. It leaves R typing of individual intermediate reducts open.

Try M = b (λu:D(U).e) with T = K(U), U = e→e as a finite control. Put L = λk:T.k z with z:D(U). Contract just the b call after supplying L. Developing the result gives e. Developing the open term instead and then replacing the call gives an application, unreachable from e. Even b (λu:D(U).b c) for c:T can expose an inner call while the open head never changes. We must remember both contractions at each call, including calls nested in the lambda body.

## Why the recursive declarations can move

Call a reduct U of Nⱼ **good** at j if Γ ⊢R U:q. The same premises give U:e. Here is why *every* reduct of Nⱼ has a good reduct. By the [exact pair calculation](route-a-supply.md#the-exact-pair-at-every-depth), Tⱼ,Bⱼ reduce to applications tⱼ,bⱼ with R types e,tⱼ→e. With P = Πk:X.b k in Γ,X:e,b:X→e, put H(P) = Πk:K(P).k Z(P). Write σ for simultaneous replacement of X,b by K(P), λk:K(P).k Z(P). The two open expressions are normal. The complete developments of tⱼ,bⱼ reduce to these expressions at tⱼ₊₁,bⱼ₊₁ by that calculation.

Join the proposed reduct with P[tⱼ,bⱼ]. Count the steps to the join from this instance as m parallel rounds. Apply [finite unfolding](2026-12-14-finite-unfolding.md#what-must-happen-in-every-finite-test) with the two simultaneous inputs (tⱼ,bⱼ) and the same open σ at every stage. Then the join reaches the m-fold development of Pσᵐ filled afterwards by tⱼ₊ₘ,bⱼ₊ₘ. The visible-lambda condition holds since the pairs are applications. Open Pσᵐ normalizes to Hᵐ(P) by contracting the operations on the bound k at each layer. Its development reaches the same form by confluence. P has R sorts e,q, and H preserves both by introduction at D(P) using q. Substitute the final pair exactly. This proves joint availability without assuming good reducts stay good.

Every reduct of Nⱼ has the form Πk:A.C where A ≡ Tⱼ and C is either B′ k with Bⱼ ↠ B′ or k Z(V) with Nⱼ₊₁ ↠ V. Indeed any lambda reduct of Bⱼ is below its first lambda by [head factorization](../research/claims/C038.md#1-the-descent-test), and the heads k and h persist. Every such product reduces further to

    Πk:K(U). k Z(U)          with U good at j+1.

Join with the displayed head computations, then join both residual copies of Nⱼ₊₁ and choose one good reduct below the join. Only the outer layer is required. U itself can still have a delayed body.

Here is the comparison used **inside** proofs. A pass is structural on syntax, including annotations. In addition allow the following whole changes anywhere, with j arbitrary. The fixed terms in Γ are weakened under local binders.

* W ≡ e may become e. W ≡ Tⱼ may become K(U) for U good at j+1.
* Any reduct of Nⱼ may become any good reduct at j.
* B′ a may become a′ Z(U) for Bⱼ ↠ B′, U good at j+1 and a passing to a′.

The last change is needed even if a is a lambda. A good target need not be below the particular source reduct. The changes preserve conversion. We use also passes with a variable map fixing Γ. Ordinary variables can be renamed, even identified. The two special maps and extra changes below are used separately. Conversion is **after** applying the map. For example b a with b mapped to λk:K(U).k z converts after mapping to a′ z, even though b a cannot contract at its head while open.

**Substitution at a local binder.** Write m ⇒ρ m′ for a pass with variable map ρ. If p ⇒ρ,x↦x p′ and a ⇒ρ a′, then p[a/x] ⇒ρ p′[a′/x]. Take x fresh for Γ, the distinguished variables and all images in ρ. This is the binder introduced by a structural lambda or product. The distinguished variables stay fixed during this substitution. Induct on the pass of p. Use the argument pass at every x, even when duplicated, and freshness at other lookups. Go under freshly renamed binders with both arguments weakened. The two whole conversion tests survive substitution. Fixed terms from Γ cannot contain x. At B′ c apply induction to c. These are all the base cases.

The same proof applies to the two maps below. At b c or z c the distinguished head persists and we use induction on the retained argument, if any. At b (λu:A.v), choose u fresh for a,a′ and the map, distinct from z. Use induction on v with u mapped to z. The argument pass still holds after adding this unused source name. No substitution for x changes z. The pass requires A to be a **reduct** of the fixed product, hence free of x because reduction creates no free variables. Mere convertibility would not suffice. This also proves substitution for the images used below with that condition removed. In the separate extension for (λu:D(W).v) Z(V), induction goes under an ordinary fresh binder and substitution for x commutes with plugging Z(U), which lives in Γ.

Three facts prove transport, as in the [structural argument of C093](../research/claims/C093.md#2-what-transport-gives). Details matter for the dependent return.

1. **Projection.** A pass m to m′ and m ↠ n give a pass n to some n′ below m′. Cross one step. The first two bullets still apply after reduction on the left. For B′ a follow a step in a recursively or retain a further B′. At a root contraction B′ is literally λk:A.k Z(V) by factorization. The new source a Z(V) passes structurally to a′ Z(U), changing V to U by the second bullet. Structural beta steps use the substitution result above. A source lambda can only pass structurally.
2. **Use a product.** If Πx:A.C passes to P and a passes to a′, reduce P to Πx:A′.C′ where A′ agrees with the mapped A up to conversion and C[a/x] passes to C′[a′/x]. Structural products use substitution. For a whole change to K(U) the old codomain converts to e. For a whole Nⱼ change reduce the target to the displayed outer layer. The old return is B′ a or a Z(V). Exactly the last bullet or the structural change above gives a′ Z(U).
3. **Transport.** Given R typings of the mapped variables at assignments reached by a pass from their lookups, a pass on an R subject gives an R typing with assignment reached by a pass. Use R-valid contexts. Induct on the proof with lookup in the full context. Equivalently push weakening down to lookups and axioms by its usual induction, keeping Γ fixed. Under x:A, the transported sorting of A′ makes the new context valid. Map x to x:A′ and weaken the previous images. For an application use 2 and join the domain and argument assignments by reduction. At a lambda first transport its domain sorting, extend by the new variable and transport the body. Apply the smaller product formation proof with this changed domain and the body's new assignment. Product sorting follows directly since a literal sort can only pass to itself. Assignment reduction uses 1.

For the whole changes in 3 use [uniqueness in Θ](route-a-consumer.md#a-nonfunctional-table) on a common reduct. A source convertible to e has assignment reducing to e. One convertible to Tⱼ or a reduct of Nⱼ has assignment reducing to e or literally q, since q has no axiom. Both target sorts are available by construction. At B′ a, join B′ with bⱼ. Both have D typings from R, so ordinary subject reduction and uniqueness there force the function assignment to convert to Tⱼ→e. We need no typing of unobserved reducts. Thus the old result assignment reduces to e. Transport the argument proof to obtain a′ at a type convertible to K(U). Apply it to Z(U):D(U) by joining the domains and reduce the result assignment to e. No assumption that a′ is neutral enters.

## Can a single call destroy the sort in a private comparison?

Here **no open caller typing is needed**. In any R-sorted subject in Γ, including under arbitrary binders, each of these contractions preserves the exact R sort of the whole subject.

    B′ a              → a Z(V)            when Bⱼ ↠ B′ = λk:A.k Z(V)
    (λu:D(W).v) Z(V)  → v[Z(V)/u]        when W,V are reducts of the same Nⱼ
    Z(V) a            → h V               when V is a reduct of Nⱼ.

In the first line V is below Nⱼ₊₁. The marked copies of V and W use only Γ. In each line inversion gives R typing of h V under local binders, hence V:e by lookup. Drop the unused local declarations by [strengthening](../research/claims/C027.md#moving-a-binder-without-an-inhabitant). Its product domain converts to a K, so cannot have sort r. Invert formation at e and use the same inputs to give V:q. Thus V itself is good. The first line is already a pass.

For the other lines use a separate extension of the structural pass with identity variable map. Add

    (λu:D(W).v) Z(V)  to  v′[Z(U)/u]    with v passing to v′ under u
    Z(V) a            to  h U

for U good at the same j. Use the three facts again. These clauses are on applications and stable under substitution of locals. A step in W or V keeps membership and a body step uses projection recursively. Across the root contraction use Z(V) passing structurally to Z(U) and substitute in the body pass. In the last line h V passes to h U.

For transport on the middle line invert R to the introduction body v:C, before reductions of the assigned product. The old result assignment reduces from C[Z(V)/u]. Use induction under u:D(U), since D(W) passes to D(U). This gives v′:C′ where C passes to C′. Substitute Z(U) exactly. The new type C′[Z(U)/u] is reached by a pass from C[Z(V)/u]. Project over the old result reductions and reduce the new assignment accordingly. For the last line inversion gives an assignment below V which passes to U. Choosing U = V gives the actual contraction. Take the identity pass everywhere else and lift this one through all enclosing constructors, including dependent annotations. Transport with the identity map on Γ preserves the outer literal sort exactly.

Requiring the exact **intermediate** assignment instead fails. With p ↠ q′ two distinct versions of N and q′ normal in the finite test, (λu:D(p).u r) Z(q′) has type p. Its result h q′ cannot receive p. Both can be used under λd:r inside a sorted product.

## Supplying the operation

Fix i and a good U₀ at i+1. Choose z fresh for Γ and the source, renaming all binders away from z. First supply b by L = λk:K(U₀).k z in Γ,z:D(U₀). Then supply z by Z(U₀) in Γ. The result is convertible to M[Bᵢ/b]. In each part we prove preservation of keeping s.

Starting with the original three bullets again, take any good U below U₀. Use the following extra pass clauses in part one. Map b to λk:K(U).k z. The lookup T→e passes to K(U)→e and z can be assigned D(U) by reduction. When a passes to a′ allow

    b a                to   a′ z
    b (λu:A.v)         to   v′     where v passes to v′ with u mapped to z.

Require D(Nᵢ₊₁) ↠ A in the second clause. Both clauses survive substitution at other locals and projection across source reductions. The source head b cannot contract. In the second clause ignore steps in A and follow steps in v. Neither clause acts on a product or lambda. For transport the first uses a′ at a type convertible to K(U) and returns e. In the second, inversion gives the body at an assignment reducing to e, by the product assignment of the argument. Its declaration A = D(V) passes to D(U₀) since V is a reduct of Nᵢ₊₁. Map u to z with that exact lookup. Use induction on the body proof and projection to e. No substitution of an arbitrary lambda at a mismatched domain is needed.

In part two map z to Z(U) and permit z a to become h U. The lookup D(U₀) passes to D(U). A call has an assignment below U₀ by lookup. That assignment passes to U, the type of h U. Again the source call has no root step. These verifications extend all three facts above.

## Following an arbitrary reduction

Start with an R-sorted open reduct by confluence. Keep the full open syntax. Describe an image by the variable substitution and the extra call clauses of this part only, recursively under every binder. Temporarily allow different reducts of U₀ per copy, without sorting them, and omit the condition on A. Initially use ordinary substitution.

Every single step on an image gives another such image of an open reduct. For steps inside syntax use induction. Steps in a stored copy of U₀ update that copy. A structural root contraction at an old lambda uses ordinary substitution of images. A newly exposed lambda in function position can be the supplied variable itself, giving the first call clause of the relevant part. In part one an already consumed or twice consumed b call cannot furnish a function, since the open b call has type e. At a consumed a′ z a root step requires a′ to be a lambda. Its source a cannot be b, since T→e ≡ T would give T ≡ r→Nᵢ₊₁ and then r→Nᵢ₊₁ ≡ r by injectivity. Nor can it be an applied b. Thus it is a source lambda, giving the second clause. Steps within the resulting body lift under the old binder since u was only renamed to z. In part two h U cannot expose a lambda, even with further arguments. This proves the description, including calls duplicated or revealed under earlier calls.

In part one, at every twice consumed site ordinary inversion in the **open** reduct gives A ≡ D(Nᵢ₊₁). For example A could be (λx:e.D(Y)) e with Y good at i+1. This redex is not below the product. Reduce A in the open term to a common reduct with D(Nᵢ₊₁). Only **now** use the second pass clause. It applies to the reduced open annotation D(V), never to the original arbitrary expansion. The twice contracted image omits the annotation, so these finitely many preparations leave it unchanged. A still visible annotation needs no such step. In either part reduce all stored copies further to one common good U below U₀. This yields a genuine pass from the new open reduct. Since the source keeps s, choose a further R sorting at s. Projection followed by transport gives a further R sorting at s on the image. This proves the claim.

## A private comparison and the limit

Use the [normal operands](route-a-supply.md#the-exact-pair-at-every-depth) for tᵢ and leave its last two inputs c,d unsupplied. Normalize this partial application to P. Its type is H = Πc:C.Πd:E(c).e. This merely plugs the first four inputs into the type handler whose recursive calls still have neutral heads c and d. The resulting two binders have the normalized types from the same stage calculation. Both call typings in those binders therefore apply unchanged. Its body is K of their product. In particular P:H and the two inputs have the requisite R typings, and P c d ≡ Tᵢ.

Add g:Πf:H.f c d. All three operands P,c,d and the declaration are normal. Take U good at i+1 and

    b:K(U)→e           M = b (λu:D(U).(g P) u).

The assignment of g P reduces from P c d and exposes an arrow with domain convertible to D(U) and result e. Join domains for the call on u. After any reduction in the annotation of u, choose a further good reduct there. The application still returns e. Introduce the lambda and join domains at b. This proves M keeps e, so the actual Bᵢ also works.

Even if **every written call** in U is replaced by a finite expansion ending at fresh X,b′, the comparison at (g P) u fails for the standard cuts starting from U = Πk:tᵢ₊₁.bᵢ₊₁ k (lowercase calls as in the stage calculation). A finite cut normalizes by contracting the exposed operations on k, which remains a variable. The domain demanded by g P has no normal form. Following the domain of K, the codomain of D and the domain of N gives another such stage forever, contradicting descent in a finite normal form by confluence. The separate operands contain no call to cut. Thus sharing syntactically visible recursive calls would not suffice here.

**Checks.** Run `python3.12 -B experiments/route-a-closure/private.py` (3.12.5). With one finite delayed product ending at e→e, generate caller bodies through size five over e and three variables plus targeted nested and dependent uses. Of 1,775 inputs, 37 have R sort e. They include an expanded binder and a nested call using the earlier bound variable twice. Direct compatible closure and literal R checking validate the image description and exact sort in 1,447 first-part and 5,290 second-part cases, counting across inputs. Four return comparisons include one lost exact assignment. Hiding a product behind a typed redex breaks q, so an arbitrary convertible target would be unsafe. The separate expanded-code test checks six stages of the split comparison and both contractions. Bounds are 5,000 states per finite closure, 100 head iterations per request and 500,000 shared nodes. A bounded miss stays unknown.

The pass does not handle a lambda annotation that is merely **convertible** to D(W) in the middle line. The open-caller argument can reduce it before asking for R. Can an essential comparison using Bᵢ itself prevent this preparation and force a permanent loss?
