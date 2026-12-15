# Equality at a head display

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7729710595) · [Problem](../research/problem.md)

**Historical expansion postponement (EP) and the general head test remain open.** [Test eight](#eighth-test-specialize-everything-before-the-parameter-that-blocks-the-display) excludes computing C039 equality from the existing C018 loop parameters. [Test seven](#seventh-test-returning-the-input-in-two-steps-can-still-conceal-the-entire-transport-problem) shows that recovering a sorted display even with two-step reflexivity would settle EP. The arguments are informal, with two focused Lean tests below.

## Plan before investigation

Can a recursive proof of Leibniz equality keep exposing the mandatory identity calls in [the two-branch head test](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation)? In [C039](../research/claims/C039.md#4-the-type-equality-experiment) an equality transports a continuation. A step returning that continuation literally forces a type conversion. First check what is forced just by reaching a product **after** the continuation has been applied. Then ask where the next usable equality could come from. Test unbounded lists of previous parameters, multiple choices of equality, and the recursion of [C018](../research/claims/C018.md). Compare the [paired binders](2026-12-14-head-test-limit.md) and [the actual identity supply](../research/claims/C096.md). Pivot within eight unsuccessful tests.

## First test. A fresh argument detects every use reaching a constructor

Use ordinary typing D. For a witness of the head test one can erase sort names into ★ throughout. This preserves all ordinary rules and all the required head steps and displays. Here we work in ★ with ★:★. The arguments below about a given typing use generation, confluence, ordinary subject reduction, ordinary substitution and weakening. They require no normalization. Count β steps at the head of the whole spine and never reduce under a binder in a head computation. Stop at a product, lambda, sort or variable head, allowing pending operands for a variable. On raw inputs a sort or product with pending operands also stops.

For types A,B in Γ write

    Eq(A,B) = ΠP:(★ → ★). P A → P B .

Say that E of this type **returns its input** if

    E P t  ⇝  t             in Γ,P:★ → ★,t:P A

for fresh P,t. Write c(E) for the number of head steps in that computation, leaving it undefined otherwise.

**Claim.** If E R v followed by any further operands reaches a product, a sort or a lambda at the head, E returns its input. The observation R,v and the remaining operands need not be typed. They may use additional variables. No older free variable of E is to be replaced during the observation. More precisely the claim also holds when the observed head is a variable outside Γ. When E returns its input, replacing R,v by any operands gives

    E R v  ↠  v

in exactly c(E) head steps, leaving all remaining operands untouched for those steps. Moreover A ≡ B.

For the proof, start the generic calculation with P,t. Its steps lift identically through the substitution of R,v and the extra operands. Thus an infinite generic computation precludes a finite observation. At the first generic head form the ordinary assignment is P B by subject reduction. This rules out a sort, product and lambda by generation, since a variable-headed type does not convert to a product or sort. A head in Γ would remain the same variable in the observation. P with or without arguments cannot have the assigned type. Its only possible assignments after zero or one operand convert to ★ → ★ or ★, and it cannot take more. The variable t cannot take an operand, so the only possibility is t alone. Variable generation gives P A ≡ P B, hence A ≡ B by confluence and projection at the variable head. The exact length assertion uses determinism and preservation of head steps by substitution, also when further operands are pending.

In particular an ordinary inhabitant of Eq(A,B) when A and B are incompatible can have no such observable use. No claim is made that the equality type is empty. In the other direction, even when A ≡ B it is the head calculation that matters. Reflexivity at a convertible type does return the input, in two head steps.

### What is actually returned?

If E returns its input, E reduces to

    λP:★ → ★.λt:P A′.t         for some reduct A′ of A .

Indeed to reach t on the generic spine, E must first expose a lambda. Its annotation converts to ★ → ★ by generation. After consuming the fresh variable P the body must expose another lambda. The first substitution was just renaming to a fresh variable. Replay these steps under the first lambda. Likewise, after supplying t the last steps to the variable can be replayed under the second binder. Its annotation converts to P A by ordinary generation of the two products. Reduce the first annotation to its normal form, the second to a common reduct with P A. This gives the stated term, without any requirement that A normalize. Conversely a reduction to that form forces the generic result by standardization at a variable, or by head factorization of the two lambdas and the final variable.

## Second test. Forcing just the applied result in C039

In the generic context use X:★, B:★, E:Eq(★ → B,X). Let

    I(X) = λz:X.z
    C = λT:★.(X → T) → ★
    K(u) = Πk:((X → B) → ★). k (λh:X.(u h) ★)
    Q = λu:(X → ★ → B). Πr:★.K(u)
    M(X,B,E) = E C Q I(X) .

The variable u at its indicated type makes K(u) well sorted and Q has C (★ → B) up to conversion. The equality supplies the result at C X. [C039's generic calculation](../formal/FrontierResearch/CastHead.lean#L28-L40) even types M at ★ by R. In particular this is a well-typed open expression before supplying any three actuals.

For any ordinary instance of the context, **merely reaching a product from M by head evaluation** forces the first test to succeed for E. Thus X ≡ ★ → B, and the actual first product must be

    Πr:★.Πk:((X → B) → ★). k (λh:X.(I(X) h) ★) .

Indeed the path takes precisely c(E) steps to Q I(X), then one step. Neither X nor B nor either copy of the identity annotation has been preprocessed. This proves the converse too, from the generic head behavior of E to the product. Using both annotations in the head test therefore requires continuation at the very same X twice, up to weakening.

If instead the equality is used to transport λu:(X → ★ → B).K(u) below a pre-existing outer Πr, the computation of that codomain cannot be counted as part of the first head observation. The product is reached with a codomain headed syntactically by an application, so the test stops there. This is the [under-binder distinction](../research/claims/C039.md#5-two-false-extensions).

## Third test. Keep the original assignment during the actual head computation

The obstruction is stronger than a lower bound on the number of steps taken by an equality proof. It uses [the idea of replacing just the head](2026-12-15-delivery-of-identities.md#first-test-force-only-the-current-head) applied now to the result of an arbitrary observation. The following lemma applies to every PTS.

Work in a fixed ordinary context Δ. Suppose σ is a simultaneous substitution in its scope with

    for each variable x:A of Δ,   Δ ⊢D σx : A
    (σx)σ = σx .

Use the types in the current scope, **without** applying σ to A. A common example replaces one variable by an earlier term at its declaration and fixes all others, including those declared later. Multiple independent replacements are permitted. Even σ on a dependent telescope need not preserve typing of whole judgments at the substituted declarations.

Suppose Δ ⊢D m:T and mσ reaches n by a finite prefix of head evaluation. Then

    ∃w,   Δ ⊢D w:T    and    wσ = n .

In particular if n is a variable then **that very variable** has type T in Δ. No injectivity is needed for the variable images.

### Proof

In the current term replace only the head of an application spine if it is a variable x, using σx. Include zero operands. Do not replace x inside any argument. This operation preserves the original ordinary assignment. At x use variable generation and the assigned type of σx. Replay the applications with unchanged arguments by generation. To restore a final type B on a changed subject with an assignment A ≡ B, ordinary correctness gives a sorting of B unless it is a sort. For a sort B, if A is a sort it equals B, otherwise subject reduction of A to B gives the necessary sorting. This works also for a nonfunctional PTS.

By idempotence the new term expands under σ to exactly the same concrete state. A head step of that state lifts to one head step of this new term. In detail, an applied lambda already present needs only the substitution equation. For a redex at an inserted lambda the new head now supplies that lambda literally. A step inside an entire inserted image has a contractum fixed by σ, by applying σ to the step and using determinism. Pending operands above that step are unchanged. Thus the result still expands to the next concrete state and has the original assignment by ordinary subject reduction. Iterate. If wσ is a variable, w is some variable and replacing just its head gives the required conclusion.

Another useful conclusion is that if n is a lambda then there is a **lambda** with the indicated typing and exact image. If w is a variable replace it as above, using idempotence. If w is structural it must already be a lambda. The same holds at products. There is no assertion that a general w obtained this way reduces from m by β alone. In a context with a variable x and a different chosen value for x, already m = x can require the additional head replacement.

## Fourth test. An equality usable after specialization

Take Δ ⊢D E:Eq(A,B) and assume Δ ⊢D A:★, Δ ⊢D B:★. Let σ satisfy the hypotheses of test three. Assume Eσ returns its input, in the raw sense of the head calculation on fresh variables. We obtain

    A ≡ B    in the original syntax.

Indeed extend by P:★ → ★ and t:P A, fixing the two new names. Use test three at E P t, which has type P B. Its expanded calculation ends at the variable t. Thus t has type P B in the original context. Project at P as in test one. We did not need the typing of Eσ in this same extended context.

More generally, if Δ ⊢D E:Πx:A.D and (Eσ) y head-evaluates to y on a fresh variable, then D is convertible to A weakened under the binder. Give y the original type A and repeat the proof. This excludes even a specialized identity that was meant to turn a generic term with no product reduct into a function at a generic product type. The condition on the **other actuals** matters.

### An opaque equality cannot produce the next usable equality

Fix arbitrary typed X,B and E:Eq(★ → B,X) in Γ. Suppose a proposed producer has the following ordinary typing in a longer context, with z fresh:

    Γ,z:Eq(★ → B,X) ⊢D D : Eq(V(z), M(X,B,z)) .

Require that V(z) and M(X,B,z) are ordinarily sorted at ★ and that V(z) reaches a product with z still an opaque variable. The term D and both endpoints can have further ordinary parameters, kept fixed in their context or supplied under test three. Either endpoint in the equality may be changed up to ordinary conversion.

Then D[E/z] **cannot return its input**. Otherwise V(z) would convert to M(X,B,z) by the preceding result. But M(X,B,z) has neutral head z. No reduct can have product head. This argument allows the actual X and B to have arbitrary nonnormal computations and to be convertible as X ≡ ★ → B. Even if E is the two-step reflexivity proof and M(X,B,E) immediately produces the intended next display, D[E/z] cannot furnish the next equality observation.

In particular there is no two-stage implementation of the following kind. Feed M(X,B,E) as the next type parameter to a second copy of M, with any well-sorted B′, and obtain its proof from a term D as above with V = ★ → B′. The outer computation cannot reach a product. If it did, test one applied to the outer equality in its actual typing context would contradict the conclusion just proved. This excludes an unbounded chain of such producers as soon as **one** required link has that open typing. There is no assumption that the actual proof reduces to a literal reflexivity term before it is used, that the two stages use the same term, or that the computation has a uniform head-step bound.

The same obstruction works with any head application of z in place of M and any endpoints where the two generic types are not convertible. For instance suppose a single abstract state variable s:S is meant to provide projections U(s):★, V(s):★ and E(s):Eq(V(s),U(s)). If E(a) returns its input at **one** typed state a from the earlier context, then U(s) ≡ V(s) at the abstract state. A ready V(s) already forces a ready U(s). This applies to ordinary definable projections from higher-order encodings, not just to a literal tuple of parameters.

### No typing of the specialized equality is necessary for this exclusion

One can even drop the actual typing requirement in the last use of test one, retaining test three's hypotheses. Suppose (Eσ) R v followed by any operands reaches a constructor. Run (Eσ) P t with fresh P,t as before. Infinite head reduction would persist through this application. A terminal head form has a typed preimage on the E P t side by test three. Expose just the head in this preimage once before considering cases. Since the substitution is idempotent, the head and the number of operands now agree with the observed ones. In detail, if σx starts with an application spine, after replacement its arguments are in the preimage too, and substitution fixes the new head. Ordinary generation excludes a product or sort with pending operands. A bare constructor is impossible at type P B. By test one's generation argument the only possibilities are t alone or an older variable head. The latter blocks the following application. The former gives the original contradiction. This clarification was suggested in independent review.

## Fifth test. Allow genuinely dependent later declarations

We give a necessary condition on the declaration **and the behavior of the value actually supplied**. It permits arbitrary ordinary substitutions here. The corresponding test of the type alone in [C042](../research/claims/C042.md) concerns a different question on the argument classes.

Take an ordinary context Γ, a telescope Δ over Γ, and an ordinary simultaneous substitution σ supplying Δ from Γ. Thus the actual dᵢ for xᵢ:Tᵢ has type Tᵢσ, using the earlier images. Assume

    Γ,Δ ⊢D E : Eq(A,B)      A ≢ B         Eσ returns its input .

Require ordinary sort ★ for A,B in Γ,Δ. Then there is a specific xᵢ with all the following properties.

1. We cannot give dᵢ its **original** type Tᵢ in Γ,Δ by ordinary typing.
2. Before supplying Δ there is a finite exposure of the declaration

       Tᵢ ↠ Πu₁:L₁.…Πuₙ:Lₙ.R       with R headed by uⱼ
                                      for some 1 ≤ j ≤ n .

   Each new formal stays free while the next product is exposed. The head of R may have operands. One can use head steps at each field. In particular n > 0.
3. In Γ extended by the **specialized** telescope u₁:L₁σ,…,uₙ:Lₙσ there is a head computation

       dᵢ u₁ … uₙ   ⇝   uₗ v₁ … vₘ      with 1 ≤ l ≤ n .

   The right side has ordinary type Rσ. The v's may themselves mention any of these n inputs. Each earlier occurrence of σ acts only on the old parameters Δ.
4. Starting at Lₗσ and exposing products with further fresh variables w₁,…,wₖ, for some 0 ≤ k ≤ m one reaches a field headed by **uⱼ with j < l, or by one of the w's**. More precisely, if the latter alternative never occurs one can take k = m and the head must be uⱼ, with possible operands.

If the value returns an input literally (m = 0), it can be required that

    Lₗ ≢ R                 but             Lₗσ ≡ Rσ

in the respective telescopes of length n, with weakening understood. Thus a mere projection at a generic type that already permits this projection need not be counted as the offending supply.

### Proof by keeping the fresh testing variable

Work first in Γ,Δ,P:★ → ★,t:P A. Always keep the original type P B. The concrete computation, substituting the d's and leaving P,t fresh, has a finite path to t. Head β steps preserve the original assignment and take one concrete step each. At a focused parameter xᵢ with arguments first try replacing its head alone by dᵢ if this has the original type Tᵢ in Γ,Δ. This preserves the assignment as in test three. The expanded state is unchanged since dᵢ uses only Γ. Between β steps there can be at most one such replacement: its head is no longer a variable of Δ.

No terminal constructor can have the original assignment, and P is excluded as in test one. A fixed head from Γ would block the actual computation. The case t is impossible by A ≢ B. We must encounter a parameter with the failure in 1. We will also allow a further move below at certain such encounters, so we explain 2–4 locally first.

Write the focused application as xᵢ a₁ … aᵣ with its original assignment P B. Starting with the declaration Tᵢ, every next operand requires a product up to conversion, with the ensuing type convertible to the instantiated codomain. This follows by ordinary generation from the application back to the variable and then by product injectivity on the way out. Follow the generic codomains with fresh binders before feeding the actual a's. As long as the next field exposes a product, the domain after substitution of the preceding a's agrees up to conversion with the domain used at this application. Conversion types each a at that domain since ordinary formation gives the sorting. The final instantiated type must be convertible to P B.

At some n ≤ r the generic field must stop exposing products. If all r products have been exposed the next instantiated field converts to P B and cannot be a product. A field with an infinite head computation cannot become a product or have head P under substitution. A rigid head from Γ,Δ, a lambda or a sort cannot become either required form. The only remaining possibility is a head uⱼ, as asserted. Here the a's may mention P and t, but those variables do not occur in the generic declaration. This also shows that r ≥ n > 0.

The generic products used here are ordinarily sorted by regularity and ordinary subject reduction in their respective scopes. Supply σ in them. Hence dᵢ applied to the n fresh variables is ordinarily typed at Rσ by conversion and ordinary application. Its head evaluation must terminate. Otherwise substituting the first n expanded operands and appending any remaining ones contradicts the finite actual computation. Rσ still has head uⱼ. This rules out a product, sort or lambda for the computed subject by generation. No head from Γ can reach t in the actual computation. Thus we obtain precisely 3.

Repeat the argument of 2 at the last spine in 3, this time starting at Lₗσ, leaving the w binders free and with ending type headed by uⱼ. If a w head is encountered, stop there. Otherwise every one of the m products must be exposed, since their instantiated versions are required by ordinary application. The final generic head must be uⱼ since the w's are the only variables being supplied. A head uⱼ can occur in the declaration of uₗ only for j < l. This proves 4.

Finally, in the case m = 0, variable generation gives Lₗσ ≡ Rσ. If Lₗ ≡ R already, in the **original** application replace xᵢ a₁ … aₙ by aₗ. That operand has the required assignment up to conversion by the first n application inversions. The desired instantiated R has an ordinary sorting by the formation and substitutions just described. Replay the remaining applications as in test three. On the concrete side this follows the head path of 3 through the n supplied arguments. The path takes a positive number of contractions, since the fresh uₗ cannot be dᵢ applied to n arguments literally. Thus we can make this additional move every time that case occurs. The finite path to t still forces a stop. At the stop we have all the assertions, including the incompatibility when m = 0.

## Sixth test. All three selection patterns can occur

Take a constant V = ★ → ★, start the telescope with X:★ and supply V. In each row the last declaration z receives the indicated closed term, using V where X was used. The fresh variables in the test are distinct from bound names in these terms.

* **Literal input.** Use z:Eq(V,X), supply λP:★ → ★.λt:P V.t and take E = z. In the notation above n = 2, j = 1, l = 2, m = 0. P V and P X are incompatible before supply.
* **An earlier head.** Use z:ΠP:(★ → ★).(★ → P V) → P X, supply λP:★ → ★.λf:★ → P V.f ★ and take E = λP:★ → ★.λt:P V.z P (λ_:★.t). With n = 2 we get the selected spine f ★. Its generic result comes from P at the first input after one more product in the type of f.
* **A new head.** Put H = ΠW:★.W → W and i = λW:★.λw:W.w. Use z:ΠP:(★ → ★).H → P V → P X. Supply λP:★ → ★.λf:H.λt:P V.f (P V) t and take E = λP:★ → ★.λt:P V.z P i t. With n = 3 the selected spine is f (P V) t. Opening H reaches the head W from its own telescope. Substituting P V for W produces the required result.

All three generic terms have type Eq(V,X). All three specializations give the required head calculation on P,t by direct contraction. In each case z is the only supply that lacks its original typing, by ordinary generation. One can insert arbitrarily many unused variables of type ★ with value ★ in the telescope. Testing only whether two types with fresh input heads become convertible misses the role of arguments in the last row.

### Two actual displays

Fix X = V and B = ★, so the opaque variable is z:Eq(V,V). After supplying E reflexivity at V, put X′ = M(V,★,E), B′ = K(I(V)) from that display. In this concrete instance K(I(V)) is sorted already by R since the type V permits the call at ★. We have X′ ⇝ ★ → B′. Thus a new variable

    z′ : Eq(★ → B′, M(V,★,z))

can be supplied by reflexivity at ★ → B′ **after supplying** z = E. Use ordinary conversion at the specialized declaration. M(X′,B′,z′) then exposes its display and both continuations at X′ expose the first display. Both reach V next and stop. With z opaque the proposed actual for z′ cannot have its original type since it returns its input. This makes the dependence in test five necessary even for two successful displays. There is no limit here on the number of concrete finite stages one may build by repeating this construction. At each next stage use the codomain of the **concrete** previous display as the new B′, sorted by ordinary subject reduction and product generation, with no dependence on r. For this example one can equally get that sorting by ordinary formation in the shorter context using the previous X ≡ ★ → B.

## Seventh test. Returning the input in two steps can still conceal the entire transport problem

One might try to recover R sorting of a display using the extraordinarily simple shape of a proof known to return its input. The following test shows exactly what is missing even for a literal reflexivity term. Work now in [Ω⁺](../research/claims/C088.md) with e in place of ★ for full EP, or separately in the one-sort system for EP there.

Take closed X,B,T with R sort e. Write V = e → B. Require

    T → V        T → X        V → (e → J)        X → (e → J)

where the last two targets are the same arrow (e → J). Each of the four steps is one compatible β contraction. Require the last step out of X to be a **head** step and the binder in e → J to be unused. Do not assume a sorting of J. Use

    E = λP:(e → e).λt:P T.t .

This has **all three** R assignments Eq(T,T), Eq(V,X), Eq(X,V). Introduce at the first and reduce the assigned product independently in the two fields. In fact all four choices of V or X at the two places give R-sorted assignments. The term M(X,B,E) has R sort e. As in test two, reduce the domain C V in the assigned type of E C to accept Q, then reduce C X in the returned assignment to accept I(X). No substitution lemma with mismatched declarations is being used. Its head computation takes exactly three steps.

**For these data the following are equivalent.**

1. The first product of M has a reduct with some R sort.
2. That product itself has R sort e.
3. J has a reduct with some R sort.
4. X and V have a common reduct with some R sort.

Indeed a common reduct has the form e → J′ with J ↠ J′ by head factorization at X. If it has an R sort, invert the product and substitute e for the unused binder. Conversely, any reduct as in 3 gives the required common arrow by formation with (e,s,e), for whatever sort s the reduct has. This uses precisely the rule available in Ω⁺ and in the one-sort system.

For 3 ⇒ 2, if J ↠ J′ with R sort s, the assignment at (I(X) h) can be X, then e → J, giving its application to e the assignment J′ by reduction. Introduce λh:X at X → J′, again using (e,s,e). Reduce B to J′ in the domain of k, since e → B contracts to e → J. Use k and form the two products. This proves the required R sorting without any subject reduction for R. Implication 2 ⇒ 1 is immediate.

For 1 ⇒ 3 invert the two products, the application of k and the introduction of λh. Every reduct still has this shape. The lambda body is h e or (I(X₂) h) e under h:X₁ with X ↠ X₁,X₂. In the first case all assignments of h reduce from X. In the second every assignment of I(X₂) h reduces from X₂, by introduction and inversion at the variable in the identity. Hence [head factorization at X](../research/claims/C068.md#which-product-is-relevant) bounds **every** assignment of the body by a reduct of J. Introduction supplies such an assignment with an R sorting. It is closed since J is closed. Remove the extra binders by [strengthening](../formal/FrontierResearch/Thin.lean#L116-L131).

### Can the bottom corner always be sorted after further reduction?

An affirmative answer for every such square is equivalent to EP. EP suffices by ordinary subject reduction from B. In the other direction, suppose EP fails. Use [C096](../research/claims/C096.md#where-the-bad-step-would-be) with its **constructed** body. Rename its selected domain U and its body N, with h:U. It gives

    U:e         h:U ⊢R N:e         q:L         U ↠ L
    J = N[q/h] has no R-sorted reduct.

The first and third judgments are closed and use R. They have the specified sort and assignment by the route and identity introduction. Although N may have a long telescope, h occurs exactly once, in the head of h u σ. The closed q is a monomorphic identity. Put

    a = (λh:U.h) q                 B = N[a/h]
    T = (λh:U.e → N) a             X = (λh:U.e → N) q .

The term a has exact assignment U by reducing only the assigned domain before the application. Thus B:e by the R substitution lemma with exact assignment U. Both T and X have R sort e, using the reduced domain in the second case. Contracting T at the root gives V and contracting in its argument gives X. The unique occurrence of h makes V → (e → J) a *single* compatible step at that occurrence of a. The step out of X to the same term is at the root. These data would fail all four conclusions. The reduction uses the full [C089](../research/claims/C089.md#tests) freedom of an arbitrarily long retained local context in C096. Nothing bounds it by the number of head steps.

An earlier [four-corner observation](parallel-readings.md) concerned assignments of a different subject. Here even the **types** on top and on both sides have closed R sortings. A common sorted expansion and two-way R evidence of equality still leave the demand for a sorted common reduct. The construction is conditional. It supplies no actual failed square.

## Eighth test. Specialize everything before the parameter that blocks the display

The order of the telescope matters more than the number of selection patterns. In test five suppose A has a product head and B has head xᵢ, with any arguments. A selector satisfying all the conclusions of that test can be required **strictly after i**. More generally, order the telescope in any way permitted by the dependencies of its declarations. Supply the prefix before xᵢ, retaining the rest as variables at their specialized declarations. The incompatibility persists regardless of earlier arguments. In that new problem dᵢ always has its declared type by weakening. Test five therefore gives a strictly later selector. By moving every parameter independent of xᵢ before it, the selector can be required to depend transitively on xᵢ. It is its *partly specialized* declaration that must satisfy the test. This argument uses that each actual lives over Γ without the telescope. The same reasoning applies to any two endpoints still incompatible just before that supply.

### The last argument in C018

Use [C018's notation and typing](../research/claims/C018.md#why-the-initial-type-is-legal) locally. In particular, taking U, σ, Δ, d and S from there, work with

    x:U,   y:σ x Δ,   c:E x          where E x = Πp:(U → ★). σ x p → p (d x)
    N(x,y,c) = c Δ y (S c) .

In the loop this N is the recursive value passed to F. It has ordinary sort ★. Suppose one changes the body of h₀ to use **any** proof D(x,y,c) of

    Eq(V(x,y,c), N(x,y,c))

with ordinarily sorted endpoints and V ready, for example V = ★ → B(x,y,c). One can also reverse the equality. Additional earlier parameters are allowed. The claim needs no typing of an entire proposed new loop.

**At no ordinary instance of these arguments can that proof return its input.** Indeed specialize every earlier parameter including x,y to the actual terms. The generic head of N is still c and V still has a product head. The remaining supply of c is at its original type E x with x fixed. Test four gives the contradiction. In particular the expression M using this evidence, recursive X = N and any indicated B, cannot even reach the proposed first product. The same exclusion applies to any instance in which V becomes ready just by the earlier supplies. The method permits dependent changes to the declarations of y and c from the original open version, provided the indicated ordinary judgments hold after the changes.

This rules out using equality **computed from the existing parameters** to change the unapplied identity of C018 into the applied one by C039. It does not require the earlier arguments to be normal or the loop to have bounded head time. Merely observing that the supplied c selects its second input with two operands, as it indeed does in the loop, would have left this attempt alive under test five. With a new argument after c that depends on c and itself meets the selector condition, the exclusion need no longer apply. The two-stage example above uses exactly this freedom.

## Boundary and next question

Stop this approach here. A new dependent argument can supply literal reflexivity after earlier specialization. The critical obligation then remains to align the assigned types through a dependent codomain. The four-step square above shows why fast head evaluation of evidence cannot by itself justify the alignment. In the other direction the C096 body N in that construction starts with a long telescope, so an infinite head tree is not forced. For example take the retained context length greater than two. On the X branch the codomain J starts with Πu:Y.ΠΓ.… rather than the required application to u beneath its binder. The [paired-binder control](2026-12-14-head-test-limit.md) gives a stronger warning even for all subterms after arbitrary reductions.

The next question is whether one can prove existence of a sorted common reduct without assuming it in the typing of a dependent argument. The exact declaration of that argument can be individually sorted while the actual only has a smaller assignment. Neither a general transport theorem nor a concrete counterexample follows here. The [refutation of the printed rule](../research/claims/C001.md) is separate.

## Checks and limits

Independent read-only review checked tests one to seven including the projection case, specialized observations with raw operands and the single use of h in C096. It prompted the explicit head exposure in test four and clarification of the order of supplies. Test eight applies the earlier results after an ordinary prefix substitution. The comparisons in test seven use (e,s,e) directly, avoiding any need for sort uniqueness.

Two focused experiments passed using Lean 4.33.1 with the cached imports on local base `fdd2c0330bc3a94bab4d984db87ceb7703ef9abf`. Run each block separately from `formal/` with `LEAN_NUM_THREADS=1 lake env lean --stdin`. These experiments check only the stated steps. They are outside the formal library. No new axioms or proof holes are used.

### Does a product observation force the fresh test result?

The first block tests the key generation step of test one for arbitrary specifications. The two newest variables have the indicated lookups. The type of the predicate ends in a sort, and only those two variables may receive non-variable images. One more argument makes the observed product require a lambda on the left. The axiom report for `active` listed `propext, Classical.choice, Quot.sound`.

```lean
import FrontierResearch.PredicateHeadSplit
import FrontierResearch.FreshApplied

namespace FrontierResearch.CastObservation
open Tm Regular Uniqueness FreshApplied
open Spines (feed)
open TwinStream (Head)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
    {A B T U L K f m a : Tm S} {σ : Nat → Tm S} {s : S} {args : List (Tm S)}

theorem rigid (r : Red (app (var 1) A) T) :
    ∃ X, T = app (var 1) X ∧ Red A X := by
  obtain ⟨v, x, h, q, tail⟩ := Root.fromApp r
  have eq : v = var 1 := by
    refine h.preserve (Q := fun y => y = var 1) ?_ rfl
    intro m n e p
    subst m
    cases p
    rfl
  subst v
  rcases tail with t | ⟨_,_,e,_⟩
  · exact ⟨_, t, q⟩
  · cases e

theorem start (d : D P Γ (feed f args) T) :
    ∃ U, D P Γ f U ∧ (args ≠ [] → ∃ A B, U = pi A B) ∧
      (∀ s, Ends U s → Ends T s) := by
  induction args generalizing f with
  | nil => exact ⟨_,d, fun h => (h rfl).elim, fun _ h => h⟩
  | cons a xs ih =>
    obtain ⟨_, g, _, c⟩ := ih (f := app f a) d
    cases view g with
    | app h _ e => exact ⟨_, h, fun _ => ⟨_,_,rfl⟩, fun s t => c s ((t.call a).change e)⟩

theorem firstLam (h : Head (app f a) (pi K L)) : ∃ X Y, Head f (lam X Y) := by
  generalize e : app f a = m at h
  generalize t : pi K L = n at h
  induction h generalizing f with
  | nil => cases e; cases t
  | cons p _ ih =>
    subst_vars
    cases p with
    | root => exact ⟨_,_,.nil⟩
    | left r =>
      obtain ⟨_,_,q⟩ := ih rfl rfl
      exact ⟨_,_,.cons r q⟩

theorem active (t : Lookup Γ 0 (app (var 1) A)) (p : Lookup Γ 1 U)
    (c : Ends U s) (d : D P Γ m (app (var 1) B))
    (others : ∀ i, ∃ j, σ (i+2) = var j)
    (obs : Head (app (m.sub σ) a) (pi K L)) :
    Head m (var 0) ∧ Conv A B := by
  obtain ⟨_,_,opened⟩ := firstLam obs
  rcases PredicateHead.splitLam opened with ⟨_,_,h⟩ | ⟨i,as,n,h⟩
  · cases view (Subject.reduction d h.red) with
    | abs _ _ e =>
      obtain ⟨_,u,v⟩ := e.join
      obtain ⟨_,rfl,_⟩ := rigid v
      obtain ⟨_,_,bad,_⟩ := u.pi_inv
      cases bad
  obtain ⟨W,g,k,j⟩ := start (Subject.reduction d h.red)
  cases view g with
  | varAt b e =>
    match i with
    | 0 =>
      cases lookupEq t b
      have no : as = [] := by
        apply Classical.byContradiction
        intro l
        obtain ⟨_,_,rfl⟩ := k l
        obtain ⟨_,u,v⟩ := e.join
        obtain ⟨_,rfl,_⟩ := rigid u
        obtain ⟨_,_,bad,_⟩ := v.pi_inv
        cases bad
      subst as
      refine ⟨h,?_⟩
      cases view (Subject.reduction d h.red) with
      | varAt l w =>
        cases lookupEq t l
        obtain ⟨_,u,v⟩ := w.join
        obtain ⟨_,rfl,q⟩ := rigid u
        obtain ⟨_,eq,r⟩ := rigid v
        cases eq
        exact (Conv.red q).trans (.symm (.red r))
    | 1 =>
      cases lookupEq p b
      obtain ⟨_,r,z⟩ := j s (c.change e)
      obtain ⟨_,rfl,_⟩ := rigid r
      cases z
    | i+2 =>
      obtain ⟨_,w⟩ := others i
      exact (n _ w).elim

#print axioms active
end FrontierResearch.CastObservation
```

### Can the simulated head run keep the exact original assignment?

The second block tests the preimage and final-variable conclusions of test three, for every specification. The axiom report for `fresh` listed `propext, Quot.sound`.

```lean
import FrontierResearch.PredicateHead
namespace FrontierResearch.HeadReplay
open Tm Regular Uniqueness WeakHead TwinStream
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
    {m a f n A B T : Tm S} {σ : Nat → Tm S} {i : Nat}

def expose (σ : Nat → Tm S) : Tm S → Tm S
  | var i => σ i
  | app g b => app (expose σ g) b
  | w => w

theorem change (g : D P Γ m A) (d : D P Γ n B) (c : Conv A B) :
    D P Γ m B := by
  rcases regular d with ⟨s,rfl⟩ | ⟨_,t⟩
  · rcases regular g with ⟨_,rfl⟩ | ⟨_,t⟩
    · cases sortEq c
      exact g
    obtain ⟨_,r,v⟩ := c.join
    cases v.fromSort
    exact .conv rfl g (Subject.reduction t r) c
  · exact .conv rfl g t c

theorem typed (x : ∀ {j U}, Lookup Γ j U → D P Γ (σ j) U) (d : D P Γ m T) :
    D P Γ (expose σ m) T := by
  induction m generalizing T with
  | var i =>
    cases view d with
    | varAt l e => exact change (x l) d e
  | app f a ih _ =>
    cases view d with
    | app p q c => exact change (.app (ih p) q) d c
  | _ => exact d

theorem exposeEq (idem : ∀ j, (σ j).sub σ = σ j) (f : Tm S) :
    (expose σ f).sub σ = f.sub σ := by
  induction f with
  | var => exact idem _
  | app _ _ ih _ => exact congrArg (fun z => app z _) ih
  | _ => rfl

theorem stepMap (r : Step m n) (σ : Nat → Tm S) : Step (m.sub σ) (n.sub σ) := by
  induction r with
  | root => rw [sub_inst]; exact .root
  | left _ ih => exact .left ih

theorem step (idem : ∀ j, (σ j).sub σ = σ j) (p : Step (m.sub σ) n) :
    ∃ w, Step (expose σ m) w ∧ w.sub σ = n := by
  induction m generalizing n with
  | var i =>
    change Step (σ i) n at p
    have h := stepMap p σ
    rw [idem i] at h
    exact ⟨_, p, PredicateHead.det h p⟩
  | app f a ih _ =>
    change Step (app (f.sub σ) (a.sub σ)) n at p
    generalize e : f.sub σ = g at p
    cases p with
    | root =>
      have k := (exposeEq idem f).trans e
      have u : ∃ A b, expose σ f = lam A b := by
        cases f with
        | var => exact ⟨_,_,e⟩
        | lam => exact ⟨_,_,rfl⟩
        | _ => cases e
      obtain ⟨A,b,r⟩ := u
      rw [r,sub] at k
      cases k
      rw [expose,r]
      exact ⟨_,.root, sub_inst _ _ _⟩
    | left q =>
      subst g
      obtain ⟨_,s,rfl⟩ := ih q
      exact ⟨_,.left s,rfl⟩
  | _ => cases p

theorem replay (x : ∀ {j U}, Lookup Γ j U → D P Γ (σ j) U)
    (idem : ∀ j, (σ j).sub σ = σ j)
    (d : D P Γ m T) (h : Head (m.sub σ) n) :
    ∃ w, D P Γ w T ∧ w.sub σ = n := by
  generalize e : m.sub σ = b at h
  induction h generalizing m with
  | nil => exact ⟨_,d,e⟩
  | cons p _ ih =>
    subst_vars
    obtain ⟨_,q,k⟩ := step idem p
    exact ih (Subject.reduction (typed x d) q.red) k

theorem fresh (x : ∀ {j U}, Lookup Γ j U → D P Γ (σ j) U)
    (idem : ∀ j, (σ j).sub σ = σ j) (d : D P Γ m T)
    (h : Head (m.sub σ) (var i)) : D P Γ (var i) T := by
  obtain ⟨w,g,e⟩ := replay x idem d h
  cases w with
  | var j => rw [← e]; exact typed x g
  | _ => cases e

#print axioms fresh
end FrontierResearch.HeadReplay
```
