# A certificate for the shifted arguments

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7739482729) · [Problem](../research/problem.md)

**Results.** A [modified loop](#fifth-test-make-the-return-depend-on-the-handler-itself) passes the actual handler through both branches at any chosen finite depth. A [fixed function in ★](#seventh-test-one-fixed-function-for-which-a-first-product-would-suffice) would give a counterexample as soon as one closed ordinary operand makes the function reach a product. [Two finite probes](#eighth-test-a-check-on-the-operand-alone) characterize that premise. Such an operand must fail to normalize even with annotations erased. Its existence, the general head test and historical expansion postponement (EP) are **open**.

## Plan before investigation

The [equality test on C018](2026-12-15-equality-at-a-head-display.md#the-last-argument-in-c018) keeps the last argument c open. Try a later argument depending on c, carrying evidence that its actual value was obtained by shifting the original argument finitely often. Test the handler supplied to c as well. Can the evidence produce the missing conversion before a product in the [two-branch test](2026-12-15-literal-fields-at-a-finite-cut.md)? If it works, inspect the actual syntax of both children at their heads. Check [C018](../research/claims/C018.md), [C039](../research/claims/C039.md), [C046](../research/claims/C046.md), the [paired-binder control](2026-12-14-head-test-limit.md) and the unbounded [dependent supply](../research/claims/C089.md). Pivot within eight unsuccessful tests.

## First test. Add exactly the missing later argument

Use ordinary ★, with e its sole sort. Take U, σ, d, Ω and J as in [the original calculation](../research/claims/C018.md#a-loop-with-a-visible-identity). In particular for p:U → e put

    p⁺ = λx:U.p (d x)
    J p = Πx:U.σ x p → p x
    E x = Πp:(U → e).σ x p → p (d x)
    S c = λp:(U → e).c (p⁺)
    h⁺ = λx:U.h (d x)
    c₀ = λp:(U → e).λh:J p.h Ω h⁺ .

The shifts depend on the argument types. We have σ (d x) p ≡ σ x (p⁺), σ Ω p ≡ J (p⁺), h⁺:J (p⁺) for h:J p, S c:E (d x) for c:E x, and S c₀:E Ω. The type of c₀ itself is Πp:(U → e).J p → p Ω. Put xᵢ = dⁱ Ω, cᵢ₊₁ = S cᵢ. Thus cᵢ₊₁:E xᵢ.

The following predicate is well formed before defining the new Δ. Write P for its bound motive only in this display.

    M = Πx:U.E x → e
    Reach x c =
      ΠP:M. P Ω c₁ →
        (Πz:U.Πa:E z.P z a → P (d z) (S a)) → P x c .

With fresh names, the base q₀ takes P,b,s and returns b. Given q:Reach x c, the step q⁺ takes P,b,s and returns s x c (q P b s). The binder types are those two displayed domains at P. Thus q⁺:Reach (d x) (S c) and qᵢ₊₁ = qᵢ⁺ gives qᵢ:Reach xᵢ cᵢ₊₁. This is an elimination principle for the indicated motives. No induction predicate on q itself or canonicity of all inhabitants is assumed.

Take

    Δ x = Πc:E x.Reach x c → e
    h₀ = λx:U.λy:σ x Δ.λc:E x.λq:Reach x c.B(x,y,c,q)
    hᵢ₊₁ = hᵢ⁺
    Tᵢ = cᵢ Δ hᵢ cᵢ₊₁ qᵢ .

Here Δ is the corresponding lambda. Require just B:e in the written scope, so h₀:J Δ. Then T₀:e. More generally put pᵢ equal to Δ shifted i times. We have hᵢ:J pᵢ, cᵢ Δ ≡ c₀ pᵢ, and pᵢ Ω ≡ Δ xᵢ. Thus all Tᵢ have ordinary sort e. The weak-head computation is

    Tᵢ ⇝ hᵢ Ω hᵢ₊₁ cᵢ₊₁ qᵢ
       ⇝ B(xᵢ,hᵢ₊₁,cᵢ₊₁,qᵢ) .

The delayed input available in B is

    N(x,y,c,q) = c Δ y (S c) q⁺ : e .

Indeed c Δ y has type Δ (d x). At the above instance N is literally Tᵢ₊₁ with the chosen definitions. In particular this supplies a later argument depending on c, generated in a finite program without any change in the recurrence. The proof can actually compute at its concrete instances. For example give q the constant motive with value (e → e) → e → e, the Church zero and a step ignoring z,a and taking Church successor. The i-th input gives the i-th Church numeral by induction. A claim that no later selector could be passed here would fail.

## Second test. The open handler

Try in B to use a proof of the ordinary Leibniz equality

    Eq(V,N) = ΠF:(e → e).F V → F N

in either direction, with V already reaching a product. The intended role is the [equality trick](2026-12-15-equality-at-a-head-display.md#second-test-forcing-just-the-applied-result-in-c039) for the applied identity. Returning an input means reducing by weak-head steps to t after application to fresh F and t of the first predicate application type. Typing alone does not suffice.

**No such proof returns its input at any of these actual stages.** First specialize x,c,q to xᵢ,cᵢ₊₁,qᵢ, leaving y open. Their declarations are independent of y. Then N makes head steps to

    y Ω y⁺ cᵢ₊₂ qᵢ₊₁ .

Here y has type σ xᵢ Δ, convertible to J pᵢ₊₁. V has a product head, hence cannot convert to N. The remaining actual hᵢ₊₁ has the declared type of y with all other arguments fixed. By [head replay](2026-12-15-equality-at-a-head-display.md#third-test-keep-the-original-assignment-during-the-actual-head-computation) the computation to t after this one substitution would give t the target predicate application already in the open context. Variable generation and projection at F contradict the different heads.

In particular V can be e → L where L still depends on y. The argument also works when V becomes ready only after specializing x,c,q. It works with any number of further parameters, including ones supplied by arbitrary expressions in y, **provided they already have the required ordinary typings with y open** and the two head forms remain as stated. First substitute those expressions as well. Thus simply adding a proof of joint reachability of x,c, or an arbitrary family of consequences of that proof, does not give the needed equality. A later proof of a property of y itself would have to avoid this generic supply argument.

## Third test. Can the handler be forced after reaching a product?

The following argument avoids requiring any particular equality term. It combines [head replacement](2026-12-15-equality-at-a-head-display.md#third-test-keep-the-original-assignment-during-the-actual-head-computation) with the [classification of repairable mismatches](2026-12-15-literal-fields-at-a-finite-cut.md#first-test-what-repairs-a-mismatch).

Work in any ordinary context with distinct declared variables u₁,…,uₗ. For each uᵢ allow a definition bᵢ using only older names, ordinarily typed at **its original declaration**, before any expansion. Expand these names transitively, writing ρ for the resulting substitution. Expanding is only a raw operation here. It need not preserve ordinary typing under unchanged later declarations.

Let M be ordinarily sorted before expansion and Mρ reach a product. Track head evaluation by expanding a defined variable **at the head alone**, including when it has no operands. Otherwise take ordinary head steps, stopping at a product. This does terminate there. A replacement leaves the full expansion unchanged, and consecutive replacements at a head descend in the definition order. A head beta step with any stack copies to one concrete head step. At a stop the shape of the expanded state forces an actual product. Every intermediate open state keeps the original ordinary assignment. At a head replacement give bᵢ the assigned type of uᵢ by variable generation and ordinary conversion, and replay the applications, leaving all operands unchanged. Use ordinary subject reduction for each beta step. Thus the final **open** product G is ordinarily sorted and Gρ is literally the first concrete product.

Assume that no fully expanded image of a defined variable is any of the following.

* A product Πk:Z.k L with L one of the displayed lambdas.
* A displayed lambda λh:X.h a or λh:X.(I(Y) h) a.
* A literal identity.

Then the component trees of G and Gρ agree, including every mismatch. Consequently **no defined variable remaining in G is ever looked up in any subsequent head computation**, along any observed branch. Indeed any change from mismatch to success requires a listed image, and success already present is preserved. Each open selected child must reach a product by generation. Its path therefore cannot consult a variable while it is open, and copies exactly under expansion. Iterate at arbitrary depth. This proves the assertion for the original marking. When a definition was looked up during the initial path, any defined variables in its supplied code retain their marks. The rest of the inserted body is now ordinary syntax. For instance an inner lambda in a supplied body can still be executed later.

If one only wants the no-lookup conclusion under P(Mρ), one can replace the syntactic exclusions by requiring that no expanded image have a proper subterm with P. Apply test one of the linked classification to G. This last version makes no assertion of identical failing trees.

### At an actual application

Suppose f has ordinary assignment Πx:D.F and the whole term f a b₁ … bₗ is ordinarily sorted using this product at the indicated application, with a:D. It suffices that

    f u b₁ … bₗ

be ordinarily sorted with u fresh at D and all other expressions unchanged. Give u the definition a and apply the result. This is automatic for a nondependent F, by reusing the assignment of f a and the typing of the unchanged stack. More generally it suffices that F convert under x to a term independent of x, by joining F[u/x] and F[a/x] and using ordinary conversion to the former stack's requested assignment. The criterion can also be used directly with a dependent F if the new applications type. The operand a need not be normal. The conclusion tracks only the marked supply of a, even if some of the bᵢ contain identical terms.

## Fourth test. Apply this to the actual C018 computation

Take **any** p:U → e, h:J p, and finite suffix r of arguments for which

    c₀ p h r

is ordinarily sorted and reaches a product. Use a handler h which avoids the three syntactic exceptions of test three, for example any lambda immediately returning another lambda. Since c₀ p has type J p → p Ω, we may replace this very h by a fresh name H:J p. In particular r may contain evidence depending on any earlier arguments and even closed-over occurrences of h. Nothing in the stack has to be retyped at a changed result. The head path exposes

    H Ω (λz:U.H (d z)) r .

Replace the first H only and continue by test three. At the first product **every surviving copy of the marked H is forever unconsulted on the entire observation tree**. This includes any copy propagated through the argument λz:U.H (d z). The result does not assume a bound on the number of uses of H before reaching the product. It requires neither P nor termination of any calculation outside the observations.

The same proof applies to cᵢ Δ hᵢ r, since cᵢ Δ has the indicated nondependent product at pᵢ up to conversion. The original h₀ of test one is safe. Later hᵢ are lambdas λx:U.hᵢ₋₁ (d x) with a lambda in the function position of the body, hence are neither identity nor displayed lambda. With the mark on hᵢ the next handler hᵢ₊₁ supplied as y is literally its shift, in the sense of the marked computation. Applying any such surviving shift, even iterated, on a head path to a product has to reach the marked H. The shift just calls the preceding handler with the shifted first operand.

In particular, at a stage which already exposes a successful display, **no observed child can compute by entering that occurrence of the next N**. Indeed cᵢ₊₁ Δ y (S cᵢ₊₁) qᵢ₊₁ forces y, which forces H. The same holds if this expression has trailing operands or takes an initial part of its head path in the observed computation. In this assertion the expression enters evaluation as a marked call after the product. A call forced to completion earlier, with some of its internal syntax now reused, does not have this property. For the literal N in test one, substituting into the body while consuming the initial stack does not evaluate N under a product.

This excludes an infinite tree that requires these shifted handlers to resume at later observations, including proposals without a Leibniz proof, regardless of the additional fields of p Ω. It does not exclude embedding an unrelated computation inside B or running through an independent occurrence in r. A productive ordinary sequence ending at a variable instead of a product, as in the [dependent value construction](2026-12-15-carrying-a-value-at-product-formation.md), has no readiness guarantee at that variable's later arguments.

## Fifth test. Make the return depend on the handler itself

The preceding argument singles out an actual weakness of the ordinary loop. Even Δ with many fields had to be fed at a result independent of the supplied handler. Here is a different loop. Redefine the letters locally. All the following is ordinary syntax in ★.

### Keeping the type and the term as separate arguments

Set

    P X = X → ΠZ:e.Z → ΠT:e.T → e
    B X = P X → e
    U   = ΠX:e.(B X → X) → B X
    τ   = λt:B U.λX:e.λf:(B X → X).λp:P X.
            t (λx:U.λZ:e.λs:Z.λT:e.λa:T.p (f (x X f)) (P X) p T a)
    σ x = x U τ
    d x = τ (σ x)
    p⁺  = λx:U.λZ:e.λs:Z.λT:e.λa:T.p (d x) (P U) p T a       (p:P U).

Indeed x X f has type B X. The call of p in τ therefore returns a type, making the argument of t a predicate in P U. Thus τ:B U → U, σ x:B U, d x:U and σ (d x) p ≡ σ x (p⁺). The first pair of auxiliary arguments to p records the predicate itself. The shift **overwrites** that pair, leaving the second pair intact. This permits the next shift to use a different predicate in the premise without changing the index of the conclusion.

Put

    J p = Πx:U.Πy:σ x p.p x (P U) p (σ x p) y
    Ω   = τ (λp:P U.J p)
    h⁺  = λx:U.h (d x)                         (h:J p)
    c₀  = λp:P U.λh:J p.h Ω h⁺ .

Then σ Ω p ≡ J (p⁺) and h⁺:J (p⁺). For the latter, its final return under x and y is

    p (d x) (P U) p (σ (d x) p) y ≡ p⁺ x (P U) p⁺ (σ x (p⁺)) y .

Hence c₀ has type

    Πp:P U.Πh:J p.p Ω (P U) p (σ Ω p) h⁺ .

Now the written result mentions the shifted handler. The need for a special next argument is real. To iterate c₀ at an arbitrary x we would need to shift an unknown y:σ x p to σ (d x) p. The earlier shift h⁺ operates on a J term, and σ x p need not even be ready.

### Carry the map that performs this shift

Use a new input l, with its initial value l₀ and transition as follows.

    D x    = Πp:P U.σ x p → σ (d x) p
    l₀     = λp:P U.λy:σ Ω p.λx:U.y (d x)
    l⁺     = λp:P U.l (p⁺)                       (l:D x)
    E x l  = Πp:P U.Πy:σ x p.p (d x) (P U) p (σ (d x) p) (l p y)
    S c    = λp:P U.c (p⁺) .

We have l₀:D Ω since y:J (p⁺) up to conversion and y⁺:J ((p⁺)⁺). For l⁺:D (d x), use the equation for σ twice. Now S c₀:E Ω l₀. In fact for y:σ Ω p,

    c₀ (p⁺) y : p⁺ Ω (P U) p⁺ (σ Ω (p⁺)) y⁺
              ≡ p (d Ω) (P U) p (σ (d Ω) p) (l₀ p y) .

Here and below the conversion applies to the assigned type. Also S c:E (d x) l⁺ when c:E x l. In the call c (p⁺) y, the final index l (p⁺) y is now exactly the required one up to contraction of l⁺. These typings use the same shift l throughout the dependent telescope, with no claim about converting an arbitrary inhabitant of D x to the intended shift.

### A return with all the indices

Let K(x,Z,s,T,a,l,c) be **any** ordinarily sorted type under

    x:U, Z:e, s:Z, T:e, a:T, l:D x, c:E x l .

It may itself be a telescope ending in e. Define Δ:P U by

    Δ x Z s T a = Πl:D x.Πc:E x l.K(x,Z,s,T,a,l,c) .

Use the lambda with exactly the displayed input types. As an abbreviation put

    R(x,y,l,c) = K(x,P U,Δ,σ x Δ,y,l,c) .

This occurrence of R is local notation for a return, not a typing relation. Take

    h₀ = λx:U.λy:σ x Δ.λl:D x.λc:E x l.b(x,y,l,c)

for any ordinary b:R(x,y,l,c) in these four declarations. Thus h₀:J Δ. The step available **inside** the body is

    N = c Δ y l⁺ (S c)   :   R(d x,l Δ y,l⁺,S c) .

Here c Δ y has the exact index l Δ y in its ordinary return. The step does not postulate a definition of h₀ inside itself.

Take xᵢ = dⁱ Ω and iterate the indicated shifts to obtain pᵢ from Δ, hᵢ from h₀, lᵢ from l₀ and cᵢ from c₀. Then

    hᵢ:J pᵢ      lᵢ:D xᵢ      cᵢ₊₁:E xᵢ lᵢ
    Tᵢ = cᵢ Δ hᵢ lᵢ cᵢ₊₁   :   R(xᵢ,hᵢ₊₁,lᵢ,cᵢ₊₁)
    Tᵢ ⇝ hᵢ Ω hᵢ₊₁ lᵢ cᵢ₊₁ ⇝ b(xᵢ,hᵢ₊₁,lᵢ,cᵢ₊₁) .

For the middle typing, cᵢ Δ ≡ c₀ pᵢ and its result after hᵢ converts to Δ xᵢ (P U) Δ (σ xᵢ Δ) hᵢ₊₁. This follows by iterating the overwrite equation, since σ Ω pᵢ ≡ σ xᵢ Δ. For the last line the selectors pass shifted arguments without inspecting any return. The instance of N is **literally** Tᵢ₊₁. Its assigned index lᵢ Δ hᵢ₊₁ also converts to hᵢ₊₂ by unfolding the l shifts down to l₀. Thus one can use a later declaration depending on the actual shifted handler while invoking the next stage at its own shifted declaration.

## Sixth test. The very same handler can be forced later

Here is a direct check of the new dependency. Use **one fixed Δ and h₀ at all depths**. For each n ≥ 0 we build an ordinary closed input with a suffix depending on n, giving n consecutive wrapped observations on both branches. Each edge forces the actual copy of the handler supplied at the initial application, by way of its successive shifts. This is impossible in test four. The result concerns finite observations.

### The fixed part

Use

    K(x,Z,s,T,a,l,c) = ΠF:(T → e).(Πz:T.F z → e) → F a → e
    Aᵢ = σ xᵢ Δ
    b(x,y,l,c) = λF:((σ x Δ) → e).λf:(Πz:σ x Δ.F z → e).λr:F y.f y r .

This is a term at the required R. The handler h₀ of test five and Δ are now fixed, with no occurrence of the suffix. Each hᵢ₊₁ has type Aᵢ by conversion. For a variable z:Aᵢ put

    z⁺ = λw:U.z (d w)
    Dᵢ(z) = cᵢ₊₁ Δ z lᵢ₊₁ cᵢ₊₂ .

The subscripted Dᵢ denotes this call, separately from the shift type D x. Since Aᵢ ≡ J pᵢ₊₁, z⁺:Aᵢ₊₁ and

    Dᵢ(z) : ΠF:(Aᵢ₊₁ → e).(Πv:Aᵢ₊₁.F v → e) → F z⁺ → e .

Use the calculation for Tᵢ₊₁ with an arbitrary z. The result index lᵢ Δ z reduces to z⁺ by the definition of the iterated shift. In particular Dᵢ(hᵢ₊₁) is **literally** Tᵢ₊₁ with result index hᵢ₊₂ up to conversion.

### The varying suffix

Fix n. Working downwards in i from n to zero construct closed ordinary

    Fᵢ:Aᵢ → e,     fᵢ:Πz:Aᵢ.Fᵢ z → e,     rᵢ:Fᵢ hᵢ₊₁ .

Write Wᵢ = Tᵢ Fᵢ fᵢ rᵢ. Then Wᵢ ⇝ fᵢ hᵢ₊₁ rᵢ. Record its precise first product e → Bᵢ with Bᵢ closed. At n take Fₙ constantly e, fₙ constantly e → e on its two arguments and rₙ = e. Thus Bₙ = e. All dependent products below are formed in ★ under the indicated binders.

At i < n let z:Aᵢ, w:Fᵢ₊₁ z⁺. Define

    X(z,w) = Dᵢ(z) Fᵢ₊₁ fᵢ₊₁ w
    Fᵢ z = ΠL:e.
             (Πw:Fᵢ₊₁ z⁺.ΠB:e.Eq(e → B,X(z,w)) → L) → L .

Here Eq(V,X) = ΠG:(e → e).G V → G X. The call X(z,w) has ordinary sort e, even when z is open. In the continuation use the [equality display](2026-12-15-equality-at-a-head-display.md#second-test-forcing-just-the-applied-result-in-c039) with X = X(z,w) and B as supplied.

    C = λT:e.(X → T) → e
    U′(u) = Πk:((X → B) → e).k (λh:X.(u h) e)
    Q = λu:(X → e → B).e → U′(u)
    fᵢ = λz:Aᵢ.λr:Fᵢ z.
            r e (λw:Fᵢ₊₁ z⁺.λB:e.λp:Eq(e → B,X(z,w)).p C Q I(X)) .

Indeed Q has type C (e → B) up to conversion, so p C Q accepts I(X) at X → X. No product conversion of X is used here. Q only has to type the generic u.

Put Xᵢ = X(hᵢ₊₁,rᵢ₊₁), literally Wᵢ₊₁. By the next stage's **actual** computation Xᵢ ⇝ e → Bᵢ₊₁. Hence ordinary reflexivity at e → Bᵢ₊₁ has the required equality type at the concrete arguments. Take

    refl(V) = λG:(e → e).λt:G V.t
    rᵢ = λL:e.λg:(Πw:Fᵢ₊₁ hᵢ₊₂.ΠB:e.Eq(e → B,X(hᵢ₊₁,w)) → L).
            g rᵢ₊₁ Bᵢ₊₁ (refl(e → Bᵢ₊₁)) .

This gives the promised typing at Fᵢ hᵢ₊₁. Now the first head path through rᵢ passes those three actuals directly to the continuation. The proof returns Q by two steps, leaving I(Xᵢ) untouched. Thus Wᵢ reaches exactly e → Bᵢ for

    Bᵢ = Πk:((Xᵢ → Bᵢ₊₁) → e).k (λh:Xᵢ.(I(Xᵢ) h) e) .

The two children are identical up to weakening. Both start at Xᵢ. This finishes the downward construction. Each path has n successes followed by the leaf e → e.

### Origin of the handler

Mark just the h₀ argument of c₀ Δ in W₀. At the first selection it is the head of the shifted term passed for y, hence of the z received by f₀. At **each** display the two X terms come from the code X(z,w) in the continuation. They are not fetched from Bᵢ₊₁ or from any annotation in the supplied proof. On entering one, Dᵢ(z) uses this marked z and passes its shift z⁺ to the next fᵢ₊₁. Thus every edge makes a new head use of the mark. This argument follows raw beta steps with copying, independently of the conversion calculation verifying the types. It includes the last edge into the leaf.

The extra index is essential for this particular stack. In the open call replacing the marked h₀ by H:J Δ the last argument would need type F₀ H⁺. For n > 0 it cannot have this ordinary type with H open. Otherwise the application with that H would be ordinarily sorted and test three would forbid the first later consultation just proved. The earlier calls through f₀ do type with H open. This is a failure at a **specific dependent last operand**. It establishes no loss of R sorting after an admissible supply.

## Seventh test. One fixed function for which a first product would suffice

The finite suffix used the next function in two places. Keep that dependency but remove the state index. This yields an infinite list of **ordinary function and type codes**. An argument making the first one expose a product would already refute historical expansion postponement. I have no such argument.

### Generating the codes

Use the [construction for an arbitrary dependent self-substitution](2026-12-15-before-the-next-identity.md#fourth-test-any-finite-list-of-dependent-fields-can-run) with telescope

    F:e,     f:F → e .

Take the closed tuple e and λw:e.e for the constant metadata of the translation. For a next pair F,f use this substitution defining a previous pair. Keep the same Eq, C, Q, I as in test six, now taking X = f w.

    F′ = ΠL:e.(Πw:F.ΠB:e.Eq(e → B,f w) → L) → L
    G  = λw:F.λB:e.λp:Eq(e → B,f w).p C Q I(f w)
    f′ = λr:F′.r e G .

All these expressions type over the two open fields. Indeed Q expects a generic operator and I(f w) is not applied in this open calculation. Thus F′:e and f′:F′ → e. This makes the substitution legal. Use the specific product calculation of [the three-entry interpretation](2026-12-15-carrying-a-value-at-product-formation.md#a-typed-input-calculation) with this substitution for the two second components. Write F₀,f₀ for the initial resulting projections, locally to this test. They are closed with ordinary F₀:e and f₀:F₀ → e.

The operational conclusion needed here is particularly weak. Each designated function projection f* reaches a literal instance of f′ by head steps, with new designated projections in the positions of f, weakened as necessary. Each of those function projections in turn has the same property. This follows from the operational calculation in the linked construction. None of the extra fields is inspected when returning the body of the template. Use the fixed translated closed start and its actual subsequent occurrences. No other symbols are supplied by the ambient context.

One may keep a single pair of next projections throughout each occurrence of the template, since substitution into the translated product preserves this sharing. Even allowing variants at different occurrences we only need these literal facts about the reached lambda.

1. The annotation of r is ΠL:e.(Πw:D.ΠB:e.Eq(e → B,Y) → L) → L for closed D and Y under w.
2. The continuation G begins with the three displayed lambdas. In particular the last formal has type Eq(e → B,Y′) for an expression Y′ in the preceding scope.
3. C, Q and the identity argument have their displayed syntax. In particular the two selected annotations after passing that identity are each an application of a new designated function projection to w.

No identity of the raw Y and Y′, or comparison between two translated projections in different occurrences, will be needed. Only F₀,f₀ need separate initial typing. All later ordinary judgments will be obtained by generation in the **actual term being evaluated**.

### The implication

**Suppose r is a closed ordinary term at F₀. If f₀ r has any product reduct, historical EP fails.** Equivalently for this premise one can require that weak-head evaluation reach a product. We prove the stronger operational assertion that every closed ordinarily sorted and ready application of a designated f* to an operand r passes the two-branch test P.

Expose f* as above, in function position. Its application still has an ordinary sorting by subject reduction. Thus r has the displayed annotation of that actual lambda, by generation, product projection and conversion. In fresh variables

    L:e,   g:Πw:D.ΠB:e.Eq(e → B,Y) → L

the term r L g has type L. It cannot diverge in head evaluation, since any such divergence would persist with L = e and g = G, contradicting readiness of the actual application. A terminating head cannot be a product, sort or lambda at that variable type. The variable L cannot have that assignment or take any operands. Only g remains. It requires exactly three operands to reach L. The successive product codomains up to that point are literal, and no further operand is possible. This proves a finite head path to g w B p in the fresh scope.

Substitution gives a path to G w₀ B₀ p₀ with the concrete substitutions made in all three operands. All three are closed. At the actual G use ordinary subject reduction through its first two lambdas and generation at its third. Thus p₀ has type Eq(e → B₀,Y′[w₀]) with the actual annotation there. The head computation then needs a product from

    p₀ C₀ Q₀ I(X₀)

where the subscript denotes the concrete continuation fields. By the [fresh input argument](2026-12-15-equality-at-a-head-display.md#first-test-a-fresh-argument-detects-every-use-reaching-a-constructor), p₀ returns its input. More explicitly, p₀ H t at fresh H:e → e and t:H (e → B₀) has type H (Y′[w₀]). It must terminate at a head, or the actual computation would diverge. As before no constructor is possible, H has no suitable assignment, and t cannot have an operand. Thus it reaches t alone. The closedness of p₀ is used here. Substitution with the remaining argument gives Q₀ I(X₀) by head steps.

Consequently the first product has the exact wrapped display from test six, with both annotations closed applications of designated next projections to w₀, up to weakening. Both are ordinarily sorted and ready by generation at the actual display. For X contract the wrapper in ordinary typing, for Y use generation at the identity as well. In ★ unused weakenings can also be discharged by ordinary substitution of a closed inhabitant of each binder domain, using [the polymorphic inhabitant](../formal/FrontierResearch/BlockedCalls/LossChain/Closed.lean#L12-L23). This does not change the closed annotations. Repeat this implication to any finite depth. This proves P, hence the [sufficient negative test](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation).

The conclusion is about the stated single **function**, with the operand still to be found. The older finite-cut theorem does not supply that operand. In fact it excludes taking a generically typed initial operand in the two open fields and then merely instantiating them by the generated pair, if subsequent observations still enter the newly marked function projections. In the present construction these specific uses are necessary. The first exposure uses finitely many levels, and successive observations follow the next designated function at strictly increasing levels. A separately typed operand at the **concrete type** need not have that open typing. The closed divergent inhabitant alone fails, because the call r e G actually has to compute.

## Eighth test. A check on the operand alone

For a closed ordinary r:F₀ the readiness premise in test seven is equivalent to the following **two finite head paths** with fresh names. Use the literal annotation of r in the exposed function, naming the type of the continuation at L by J(L), locally to this test.

    r L g ⇝ g w B p                  L:e, g:J(L)
    p H t ⇝ t                        H:e → e, t:H (e → B) .

In the second test leave L,g open. In particular no separate evaluation of the function code at the next stage is asked for. The proof p might itself evaluate that code. The observed w,B,p need not be closed.

For sufficiency substitute the concrete e,G into the first path, then the actual C,Q into the second with the identity waiting as operand. This is exactly the successful computation of test seven. For necessity the first path was proved there. At g w B p ordinary generation gives p the equality type from J(L). Its head at H,t cannot diverge by the actual computation already established. The earlier L,g cannot now be possible heads. All their assignments after applications have a product head, are e, or are L, whereas the target assignment has fresh head H. Thus p H t reaches t exactly as in the closed case.

**The same fresh probes continue indefinitely.** At the open path to t, ordinary generation and projection at H give

    e → B ≡ Y[w] .

Recall that Y in the formal annotation is itself a designated next function projection applied to the bound w. Hence this next application to w is ordinarily sorted and ready, with L,g still open. Repeat the argument with a new pair L′,g′. Old pairs never supply a head at L′ or at an application of the new predicate H′, by exactly the preceding check of their possible assignments. The fresh path to g′ follows from readiness and generation at the newly exposed function lambda. For the equality path one can argue directly from readiness. Any divergence of p H t before substituting the newest L′,g′ and H,t would persist at the concrete continuation with the identity waiting. The earlier pairs stay fixed. This proves the repeated probes by induction, without closing over or identifying any of the accumulated pairs.

### An erased normal form is impossible

Erase the annotations of lambdas and replace every product and sort by one inert constant. Keep variables, applications and lambda bodies. Even after this erasure, **r can have no beta normal form**. Erasure commutes with substitution and takes reductions to reductions, allowing zero steps in erased parts. Suppose the erasure of the current operand has normal form N. Apply N to the fresh L,g. The result normalizes by at most two head steps, since replacing a bound name by a fresh variable creates no redex. By confluence with the first probe, that normal form must have head g and three operands. Thus N has exactly two leading lambdas, and after them a body headed by the second binder with three arguments. Fewer leading lambdas could not expose the second fresh variable as head, and more would still return a lambda. The first operand in the resulting normal form is a proper subterm of N up to renaming. It is a normal form of the erased w, since a reduction from the probe's neutral endpoint acts only in its arguments. Iterate with strictly decreasing finite size. This contradiction excludes normal forms of the erasure even when the annotations themselves have arbitrarily complex computations.

This is stronger than just requiring a nonnormalizing type in a supplied operand. For instance any operand which computes to a lambda pair and then uses only a finite chain of such normal first arguments cannot work, regardless of its equality annotations. The finite suffix of test six passes a finite number of observations in a different program. It ends before an unbounded sequence of these probes would be required.

## Checks and boundary

The arguments are informal. Independent readings checked the handler cut and its original scope, the changed shift, the finite construction, the conditional implication, fresh probes and erased normal form argument. One reading independently obtained a variant of the finite suffix with a selector and a separate equality argument. Both constructions build the evidence backwards from the next known instance. There is no claim of a uniform bound on the number of admissible local declarations.

The following focused check verifies the open self-substitution of test seven, even at the exact reduction-only assignments. It uses [CastHead](../formal/FrontierResearch/CastHead.lean#L11-L27) and the kernel-reduced [certificate checker](../formal/FrontierResearch/Certify.lean). The context is F:e, f:F → e. Field is F′, receive is G and prev is f′. Run with Lean 4.33.1 from formal using lake env lean --stdin. The axiom report for step was propext and Quot.sound. The check does not cover generating the initial projections or finding an operand.

```lean
import FrontierResearch.CastHead
namespace FrontierResearch.FirstProduct
open Tm Regular
open Loop (Term s arr)
open Delay (P)
open CastHead (eqTy build)
abbrev w (t : Term) := t.ren Nat.succ
def field (F f : Term) := pi s (arr (pi (w F)
  (pi s (arr (eqTy (app (w (w (w f))) (var 1)) (var 0)) (var 2)))) (var 0))
def receive (F f : Term) := lam F (lam s
  (lam (eqTy (app (w (w f)) (var 1)) (var 0))
    (build true (app (w (w (w f))) (var 2)) (var 1) (var 0))))
def prev (F f : Term) :=
  lam (field F f) (app (app (var 0) s) (w (receive F f)))
def ctx := [arr (var 0) s, s]
def first := field (var 1) (var 0)
def second := prev (var 1) (var 0)
theorem step : R P ctx first s ∧ R P ctx second (arr first s) := by
  have a : R P [] s s := .ax trivial
  have d : R P [s] (arr (var 0) s) s :=
    .prod (.start a) (.wk (.wk a a) (.start a)) trivial
  have v := valid (Has.start d)
  exact ⟨Certify.sound (k := 23) v rfl, Certify.sound (k := 36) v rfl⟩
#print axioms step
end FrontierResearch.FirstProduct
```

The result in [the earlier repeated delay control](2026-12-15-first-bad-subterm.md#second-test-a-finite-display-at-each-depth-does-not-suffice) already permitted arbitrarily deep finite displays on different reducts. Test six requires the same marked handler to be consulted at the later levels, including after the change of type at the concrete last argument. Test seven asks only for readiness of **one** application and differs from the earlier conditional [equality display](../research/claims/C039.md) by tying every next annotation to another instance of the same computation. An ordinary first exposure suffices only for the indicated code.

**Next question.** Is there a closed term r:F₀ which returns a triple to its fresh continuation with an equality proof returning the fresh input? A construction must type the first proof even though the assigned equality refers to a later call on the next operand. An exclusion must cover operands typed using the actual projected codes. The first candidate to test is an infinite stream of ordinary triples with the equality field filled but not yet shown to compute. Even an exclusion for this function alone would leave original R transport under [C089](../research/claims/C089.md) and the [paired-binder countertest](2026-12-14-head-test-limit.md). The [refuted printed direction](../research/claims/C001.md) remains separate.
