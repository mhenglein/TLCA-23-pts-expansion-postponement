# One fixed starting term with literal r throughout

13 December 2026 · [Issue 72](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/72) · base `05d4eb44784d489268a6fe305734ee756eb157eb`

**Yes.** [The Lean theorem](Chain.lean) gives one finite starting term W₀, one declaration k and a single sequence of finite terms satisfying

    Wᵢ ↠ Πy:Wᵢ₊₁. (k aᵢ) (λd:r.y)    for every natural i.

Here ↠ is compatible β reduction. Every Wᵢ has an ordinary sort in that same context. The initial judgment W₀:e even has a reduction-only proof. The annotation r is literal, and no aᵢ is convertible to a term weakened past y. Following the domain never requires changing the context.

This answers the last question of [issue 68](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/2af37a43e52f69d2c539679808cbe017b0ce7f60/notes/extra-argument.md). The new construction uses only the base commit named above.

## Question and route

Use e:e, r:r and just (e,e,e), (e,e,q), (q,e,e), (r,q,e). Start from a single finite ordinary typing in a fixed finite prefix. Can we repeatedly reduce to Πy:X.(k a)(λd:r.y) and continue at X? Allow full compatible β, including under binders. The head k is a variable. The first argument may use y.

The difficulty is forming r → X. A bare X:e lacks the required sort q. Passing only X through [C018](../../../../research/claims/C018.md) therefore fails at that step. Packing T and B:T→e as a Church pair also leaves a gap. On unpacking a neutral pair, y at the first projection need not have the branch’s abstract type T.

Instead use two linked recursions, one returning a type Wᵢ, the other a family Bᵢ on that type. The first builds an actual product Vᵢ = Πy:Wᵢ₊₁.Bᵢ₊₁ y. The second consumes a variable of that product type. This gives the required q sorting exactly where it matters. To get the visit, reduce the family application **under** the product. The first weak-head product by itself still has body Bᵢ₊₁ y.

## The fixed handler

Write N(T,B) for Πz:T.B z. For T:e and B:T→e, this product has both e and q by the two (e,e,_) rules. The following is the only step that uses r.

    C        = ΠA:e. A → e
    get      = λA:e. λv:A. A
    k        : Πa:(C → e). a get → e
    u(y)     = λd:r.y
    a(V,y)   = λb:C. b (r → V) u(y)
    g        = λT:e. λB:(T → e). λy:N(T,B).
                 (k a(N(T,B),y)) u(y).

Here V is the written product N(T,B), never a fresh variable at e. Then r → V:e by (r,q,e), so u(y):r → V and a(V,y):C → e. Reducing a(V,y) get to r → V gives the last application. Thus g has type ΠT:e.ΠB:(T→e).N(T,B)→e. The raw observation a(V,y) (λA:e.λv:A.v) e reduces to y. If a(V,y) were convertible to a weakening, renaming y alone would leave this observation unchanged up to conversion. Distinct variables cannot be convertible. No typing of this observer is needed. See [actionTyped, dependent and bare](Handler.lean).

For a simpler version on paper, take k:C and a(V,y) = r → V. This drops dependence on y. The kernel proof uses the packed version above.

## Paired construction

Work in the e:e fragment with a single free variable g at the displayed type. Primed letters are second components. Each pair stands for two successive arguments. The syntax needs no dependent sum or extra reduction rule. Arrows denote nondependent products. All abbreviations expand with capture-free shifts. For X:e use P X = X → e and take X′:P X.

    L X X′     = Πx:X. X′ x → e
    M X X′ p   = Πx:X. Πx′:X′ x. p x x′ → e
    F X X′     = Πp:L X X′. M X X′ p → e
    F′ X X′ t  = Πp:L X X′. Πb:M X X′ p. t p b → e.

Write Z = X,X′,f,f′ for four binders with types X:e, X′:P X, f:F X X′ → X and f′:Πt:F X X′. F′ X X′ t → X′ (f t).

    U    = ΠZ. F X X′
    U′ x = ΠZ. F′ X X′ (x Z)
    j x     = f (x Z)
    j′ x x′ = f′ (x Z) (x′ Z)
    w⟨j⟩   = λx:U. λx′:U′ x. w (j x) (j′ x x′)
    τ t    = λZ. λp b. t (p⟨j⟩) (b⟨j⟩)
    τ′ t t′ = λZ. λp b. t′ (p⟨j⟩) (b⟨j⟩).

Here j,j′ use the surrounding Z. The respective arguments t,t′ have types F U U′ and F′ U U′ t. For p:L X X′ and b:M X X′ p, the two pullbacks have types L U U′ and M U U′ (p⟨j⟩). Thus τ t:U and τ′ t t′:U′ (τ t).

    σ x       = x U U′ τ τ′
    σ′ x x′   = x′ U U′ τ τ′
    d x       = τ (σ x)
    d′ x x′   = τ′ (σ x) (σ′ x x′)
    w⁺        = w⟨d⟩
    J p b     = Πx x′. Πu:σ x p b. Πv:σ′ x x′ p b u. p x x′
    J′ p b h  = Πx x′. Πu:σ x p b. Πv:σ′ x x′ p b u. b x x′ (h x x′ u v)
    Ω         = τ (λp b. J p b)
    Ω′        = τ′ (λp b. J p b) (λp b h. J′ p b h).

In J and J′, and below, x,x′ bind U,U′ x and p,b bind L U U′,M U U′ p. In Ω′ the extra h binds J p b. Contracting the displayed lambdas gives four equations.

    σ  (d x)           p b   ↠ σ  x    p⁺ b⁺
    σ′ (d x) (d′ x x′) p b u ↠ σ′ x x′ p⁺ b⁺ u
    σ  Ω               p b   ↠ J  p⁺ b⁺
    σ′ Ω Ω′            p b h ↠ J′ p⁺ b⁺ h

Indeed, at Z = U,U′,τ,τ′ the maps j,j′ are d,d′. In the last two equations the surrounding τ,τ′ apply the two displayed functions defining Ω,Ω′ to precisely these shifted arguments.

    E x x′      = Πp b u v. p (d x) (d′ x x′)
    E′ x x′ c   = Πp b u v. b (d x) (d′ x x′) (c p b u v)
    S w         = λp b. w p⁺ b⁺
    c₀          = λp b h h′. h  Ω Ω′ h⁺ h′⁺
    c₀′         = λp b h h′. h′ Ω Ω′ h⁺ h′⁺
    Δ           = λx x′. Πc c′. e
    δ           = λx x′. λa:Δ x x′. Πc c′. a c c′ → e.

Here u,v bind as in J. The h,h′ bind J p b,J′ p b h. The c,c′ bind E x x′,E′ x x′ c. Write

    T = c  Δ δ u v (S c) (S c′)
    B = c′ Δ δ u v (S c) (S c′)
    V = Πz:T. B z
    h₀  = λx x′ u v c c′. V
    h₀′ = λx x′ u v c c′. g T B.

In h₀,h₀′ the binders u,v are specialized at Δ,δ. These have types L U U′,M U U′ Δ. Here T,B,V abbreviate the displayed expressions within the six binders.

* For c:E x x′ and c′:E′ x x′ c, the first two equations type S c and S c′ at E (d x) (d′ x x′) and E′ (d x) (d′ x x′) (S c). In the second type the last argument (S c) p b u v reduces to c p⁺ b⁺ u v.
* The type of c Δ δ u v is Δ (d x) (d′ x x′). The type of c′ Δ δ u v applies δ at those same indices to c Δ δ u v. Applying the two shifted arguments now gives T:e and B:T→e. Hence h₀:J Δ δ and h₀′:J′ Δ δ h₀. In the latter typing, h₀ x x′ u v c c′ reduces to N(T,B).
* For h:J p b and h′:J′ p b h, shifting both gives h⁺:J p⁺ b⁺ and h′⁺:J′ p⁺ b⁺ h⁺ by the first two equations. By the last two equations these fit the inputs at Ω,Ω′. Thus c₀ p b h h′ has type p Ω Ω′ and c₀′ p b h h′ has type b Ω Ω′ (c₀ p b h h′). In particular S c₀ and S c₀′ fit E Ω Ω′ and E′ Ω Ω′ (S c₀). This proves the initial typing below.

## Recurrences

For each natural i use cᵢ₊₁ = S cᵢ and hᵢ₊₁ = hᵢ⁺. Use the same updates for the primed components. Substitute the fixed handler for the variable g. Put

    Wᵢ = cᵢ  Δ δ hᵢ hᵢ′ cᵢ₊₁ cᵢ₊₁′
    Bᵢ = cᵢ′ Δ δ hᵢ hᵢ′ cᵢ₊₁ cᵢ₊₁′
    Vᵢ = Πy:Wᵢ₊₁. Bᵢ₊₁ y.

W₀ has type e by the preceding calculation and substitution. All these terms are finite. For the reductions, cᵢ p b h h′ always reaches h Ω Ω′ h⁺ h′⁺, and the primed version reaches h′ Ω Ω′ h⁺ h′⁺. Induct on i. At zero contract four lambdas. Each S update changes only the ignored p,b. Likewise hᵢ x x′ u v c c′ reaches V from the preceding section and hᵢ′ x x′ u v c c′ reaches g T B. At zero contract six lambdas. Each ⁺ update changes only the ignored x,x′.

Consequently Wᵢ ↠ Vᵢ and Bᵢ ↠ g Wᵢ₊₁ Bᵢ₊₁. Keep the outer domain unchanged and reduce the body Bᵢ₊₁ y of Vᵢ. It reaches (k a(Vᵢ₊₁,y)) (λd:r.y). This is the required visit to Wᵢ₊₁. No equality of adjacent stages is assumed. Ordinary subject reduction and product inversion give a sort for each next domain.

## What was checked

* [Seed](Seed.lean) and [Unfold](Unfold.lean) encode the finite terms and prove both recurrences simultaneously for every index. Symbols 1 through 8 abbreviate U,U′,τ,τ′,Ω,Ω′,Δ,δ in that order. Symbol 0 is ★. These names are internal to the certificate.
* [Decode](Decode.lean) and [Check](Check.lean) expand the names to closed terms in ★:★ and prove preservation of reduction and the soundness of successful reduction-only checks. [Certificate](Certificate.lean) checks the eight definitions in order, then the open seed. Splitting the certificate avoids checking the fully expanded term in one kernel computation, which exhausted the local memory budget. No native decision procedure is trusted.
* [Chain](Chain.lean) embeds ★ as e in [the exact table](../../PairWitness/Controls.lean), substitutes the typed handler and proves `counterexample` and `noDescent`. The latter excludes every well-founded rank of the stated form. The later stages have ordinary typings. Only the starting term needs the stronger reduction-only typing here.
* The [independent probe](../../../../experiments/extra-argument/literal/probe.py) replays ten visits with a budget of 64 steps per phase. It treats closed parameters and discarded annotations as opaque. It checks the untouched domain, the need to reduce the body and the raw observation of y. An e annotation, a wrong variable, a wrong head and a skipped domain are rejected. A one-step budget gives UNKNOWN. These [bounded results](../../../../results/extra-argument/literal/probe.json) establish neither typing nor infinity.

From the repository root run `python3.12 experiments/extra-argument/literal/check.py` for the probe, scoped Lean build, [statement and axiom checks](../../../../experiments/extra-argument/literal/Audit.lean) and kernel replay of all seven modules. The runner sets `LEAN_NUM_THREADS=1`. See [issue 72](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/72) for the revision and clean replay.

The [historical question](../../../../research/problem.md) remains open. This starting judgment already satisfies its conclusion with no expansion. The example uses a preceding argument and internal reduction. The [shorter-spine and weak-head bounds](../../../../notes/pair-witness.md) remain intact. A next question is whether any obligation arising in an actual proof of expansion postponement forces these domain choices.
