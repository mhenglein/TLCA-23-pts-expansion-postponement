# Two calls that would keep each other in the assigned type

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [experiment](../experiments/route-a-closure/retention.py) · Informal. Historical EP remains open.

The [earlier loop](route-a-demand.md) has a single erasing step. Here **every** reduction would preserve the next call. The problem moves to ordinary typing. A new restriction follows by editing the domains of products in the finite source program. Even supplying the head of a call dynamically cannot suffice. Infinitely often the program must supply **the entire call as one argument**, with a specific mismatch described below.

## What would settle the problem

Use [D and R](../research/problem.md) in ★:★ with (★,★,★). Take distinct variables in a fixed context

    h : ΠX:★. X                 g : ΠX:★. (★→X)→★
    m(T,U) = (h T) (h U).

Seek **one** D typing of m(T₀,T₁) at any type, and the following raw computation at every i starting at zero.

    Tᵢ ⇝ Πaᵢ:Vᵢ. g Eᵢ (λdᵢ:★. aᵢ (h Tᵢ₊₂))

Here ⇝ stops at the **first** weak-head product. There are no steps under it. Follow the argument Tᵢ₊₂ as written under the fresh binders, keeping the names free in the next computation on that side. The two sequences from T₀ and T₁ are interleaved. Eᵢ is unrestricted. The term Tᵢ₊₂ may mention aᵢ and dᵢ.

**Why it suffices.** The ordinary typing gives T₀,T₁ sort ★ and V₀ ≡ T₁. Conversely these three checks suffice. Expose the product of T₀ by subject reduction, use its ordinary sorting to convert the function, and use the domain sorting to convert its argument. By subject reduction and generation each displayed Tᵢ₊₂ also has sort ★. Since aᵢ takes h Tᵢ₊₂, Vᵢ exposes a product with domain convertible to Tᵢ₊₂. Hence Vᵢ ≡ Tᵢ₊₁ implies Vᵢ₊₁ ≡ Tᵢ₊₂ by product injectivity. Weaken to the combined telescope of earlier fresh names in order.

Take λw:★.m(T₀,T₁) for fresh w. It has a D type by correctness of types and formation in ★. Either historical ending would supply an R typing at some type. Invert introduction. A strict subproof sorts an assignment of m(T₀,T₁). Lookup and application inversion put this assignment below

    g E₀[h T₁/a₀] (λd₀:★. (h T₁) (h T₂[h T₁/a₀])).

Indeed every product used for the final application lies below the first product by [projection](../research/claims/C038.md#1-the-descent-test). Reduction cannot remove g, the lambda argument, or either h. Inverting the application therefore gives an R proof of that lambda with possibly reduced type arguments. Repeat in this smaller proof. In general instantiate aⱼ by h applied to the previously instantiated Tⱼ₊₁ and keep dⱼ fresh. Head steps to a product commute with this substitution. For independently reduced arguments project to the same product and then to its body. This proves infinite strict descent, even with weakening pushed to the leaves. No assumption on the prover's reduction policy enters.

## Eliminate a class of programs before searching

Trace both computations back to occurrences in the two finite raw inputs. At a head step bind the formal parameter to the unevaluated argument with its environment. At a product stop and continue in its body as specified above. Equivalently read back by capture-free substitution. The environments on the original computation are D-typed. At each head contraction, inversion gives an argument with an assignment convertible to the sorted domain of the receiving lambda, so ordinary conversion licenses the binding. At a retained binder extend by the fresh variable.

The source occurrence supplying a visited product has body of the form

    s (λd:K. a w)

already in the source. The path to its bound a cannot enter an image of an earlier variable, by freshness. The search never visits source binder domains. Since w becomes h T, there are only two cases. It was p U with p a variable from before the product (possibly h itself), or it was a single earlier variable z. This exhausts w because substitution preserves outer constructors except at variables and no reduction under the product is available.

**One finite edit.** Work from the inside out on the two inputs. Traverse applications and binder bodies, skipping every binder domain. Use the original D contexts. For each matching site where p or z predates a, expose the original product domain V ⇝ Πx:X.B. This is possible in the open context because a is used as a function. Replace V by Πx:Y.B as follows.

* For p U expose the declaration of p to Πt:L.Z. Use Y = Z[U′/t], where U′ is the edited U with ★ substituted for the local a,d to return to the earlier scope.
* For z use its declaration Y in that scope.

These are **raw convertible** changes. In the first case p U has assignment Z[U/t] up to conversion by application inversion. In the second, lookup gives the declaration. In both cases this is convertible to X. Substitute ★ for a,d on both sides and use the induction hypothesis on the edited U. The replacement can be an expansion. No typing of the edited program is needed.

The edit is finite because U is a proper source subterm. Never recursively edit the new domain. Re-editing longer and longer computation prefixes could change the size of the initial join each time. Changing domains cannot affect the head path to a product or the choice of the body argument. Head evaluation discards lambda annotations, stops at products and never projects out of a product domain. Induct on the evaluation with paired environments, using the old and edited copies of each argument. Corresponding readbacks are convertible, including the exposed domains, since paired substitutions are pointwise convertible.

**Descent.** In these edited readbacks replace all retained aⱼ,dⱼ by ★. Write Nᵢ for the resulting Tᵢ and Aᵢ for its first product's domain. Thus Aᵢ is a written product, and Aᵢ ≡ Nᵢ₊₁ by the original comparison and the edits. The ground substitutions do not change these head paths since they already ended at products before substitution. Call a visit aligned if the domain of Aᵢ reaches Nᵢ₊₂ by zero or more weak-head steps, stopping there even if more steps are possible.

Every p U visit is aligned. In the original open computation p is instantiated to the variable h itself. Its instantiated declaration therefore converts to ΠX:★.X by ordinary lookup. Thus the instantiated Z converts to the bound variable t by product injectivity. This conversion survives the paired changes to the environment and the grounding of earlier names. Weak-head standardization reaches t. Substitute the edited, grounded argument in these head steps. The result is precisely Nᵢ₊₂. In particular the proof does not require the source type of p to be ΠX:★.X.

Take a common reduct of Aᵢ and Nᵢ₊₁. It is a product. At an aligned visit its literal domain is a common reduct of Nᵢ₊₂ and Aᵢ₊₁. Indeed project from Nᵢ₊₁ through its first product. Its domain Aᵢ₊₁ reduces to the domain of the join, which must therefore itself be a product. Now [project](../research/claims/C038.md#1-the-descent-test) the reduction from the domain of Aᵢ to that same product through the head path to Nᵢ₊₂. This strictly decreases one finite common reduct. Hence no suffix consists only of aligned visits.

**Necessary condition.** Infinitely many visits must use a whole z whose declaration, instantiated in the edited and grounded environment, misses this head path. This remains necessary if the two starting terms are reduced first. The displayed pattern persists by first-product projection and rigidity of g, a and h, and ordinary subject reduction types the new initial call. This test concerns the stated attack, without an assertion that all EP failures have this form.

## A loop that passes every finite observation

Use the [paired C053 code](../formal/FrontierResearch/ExtraArgument/Literal/README.md#paired-construction). At the two inner calls X:★, B:X→★ replace its two handler bodies respectively by P and L below. Write u = h X and v = h V.

    V    = Πb:X. B b
    D(t) = g (B u) (λd:★. t u)
    P    = Πa:V. D(a)
    L    = λz:P. g (D(v)) (λd:★. z v)

V and P have R sort ★ and L has R type P→★. In particular z v has type D(v), and t u has type B u at t:V. For the first and second actual calls Wᵢ,Bᵢ of the paired code use suffix i on V,u,v for X=Wᵢ,B=Bᵢ. Write Dᵢ(t) for D(t) using the **next** pair. The two [head recurrences](../formal/FrontierResearch/ExtraArgument/Literal/README.md#recurrences) now give

    Wᵢ ⇝ Pᵢ = Πa:Vᵢ₊₁. Dᵢ(a)
    Bᵢ ⇝ λz:Pᵢ. g (Dᵢ(vᵢ₊₁)) (λd:★. z vᵢ₊₁).

For clarity, the fixed code uses only the result types of the handlers. At the six binders of h₀,h₀′ the two calls have assignments X:★ and B:X→★ by Δ,δ. Exact substitution types P,L there. The expected last domain of the primed handler reduces to P by applying the first handler at those very binders. For index i precompose the handlers i times with the two shifts and the c pair i times with the two pullbacks. The four σ equations in C053 match the shifted input types by domain joins. In the notation of the [paired type calculation](route-a-supply.md#the-exact-pair-at-every-depth), cᵢ applied to Δ,δ,hᵢ,hᵢ′ gives Δ at the shifted Ω pair, hence ★ after the final two arguments. The primed call gives δ there, applied to this first prefix. Its last result is an arrow to ★ with domain convertible to Wᵢ. The comparison contracts 2i+4 head redexes of Wᵢ to consume the pullbacks and four arguments of c₀. We need only this join when using Bᵢ, never an expansion to the exact arrow. Thus Vᵢ forms directly by application. No arbitrary reduction of an R subject is assumed.

* **Would-be failure.** Start both sequences at W₀, so T₂ᵢ = T₂ᵢ₊₁ = Wᵢ. Every step of the proposed attack works syntactically. But m(W₀,W₀) needs V₁ ≡ W₀. In fact no Wᵢ converts to any Vⱼ. The domain of a common reduct would be a strictly smaller one for Vᵢ₊₁ and Wⱼ. This uses that Vⱼ is already a product.
* **Why finite observations miss it.** Expose the weak head at each node and inspect both children of every binder and every argument of a neutral. All Wᵢ and Vⱼ show the same tree to any finite depth. Their domains are again in that family. In the bodies, Dᵢ(t) and Bⱼ t expose g with a first argument of the same two forms at t = h W or h V, and second argument λd:★.t (h W) or λd:★.t (h V). Here the initial t is the corresponding bound variable. This is simultaneous induction on observation depth. It cannot justify conversion.
* **Genuine typing.** Use m(Wᵢ,Vᵢ₊₁). The result Dᵢ(vᵢ₊₁) contains λd:★.vᵢ₊₁ uᵢ₊₁. Its body has assignment Bᵢ₊₁ uᵢ₊₁ which already has R sort ★ by the domain join. Stop here. This gives the product formation and hence an R typing of the outer lambda. Voluntarily opening that assignment exposes λd:★.uᵢ₊₁ vᵢ₊₂ inside the g call, restarting forever. Forcing these optional steps would give a false counterexample.

## Attempts to break the argument

* Change the dummy domain ★ to r throughout g and the handlers, in any extension of the one-sort table. Validity of g already needs r:p and a rule (p,★,t), since X:★ in the inner arrow. Even separately, at the open lambda with a:V the assignment B (h X) is normal and neutral. Any convertible assignment with a sort reduces to it, so ordinary subject reduction and lookup force the same second input ★. This rule suffices for the stopping proof even when there are other choices. A terminal-only requirement kills the open code.
* Take F:★→★, p:ΠX:★.F X, X:★. The body a (p X) needs the domain F X. Replacing it by X breaks even conversion. Supplying the identity and h makes F X head-reduce to X as predicted. Conversely, taking U = (λm:★→★.★) a at a:★→★ gives a legal h U argument for a. Grounding a in the edited domain gives (λm:★→★.★) ★. It converts to ★ but has no ordinary typing. This is why the edit uses only raw confluence.
* For a real gap take U = Πa:(★→★).g ★ (λd:★.a (h ★)). Hide its body b under (λ_:★.b) ★ to obtain Z. Pass h U to λz:Z.Πa:(Z→★).g ★ (λd:★.a z). The call has an R typing by reducing the function domain. Z reaches U internally but weak head stops at Z. Contracting this supply first makes the call visible, so one such gap is insufficient.

**Replay.** Run `python3.12 -B experiments/route-a-closure/retention.py` (3.12.5). All 341 finite pairs through four links gave R wins over 1,252 moves. The edit aligned every step in the 121 cases without whole supplies. The controls include 12 specializations of p, three synchronized whole supplies, two captured variables and two mismatches. The C053 test compares the two head recurrences and the optional opening at indices 0–6 with opaque fixed names, and compares observations at depths 2, 5, 8, 11. A separate pass expands all definitions, checking R on the actual operands and the domain joins at all seven indices (156,633 shared nodes). An initial harness advanced the c pair twice and undercounted the two paired shifts. The corrected head counts in the raw replay are 10+4i for each call and 15+4i for the following B application.

Using [tables](../experiments/route-a-closure/hunt.py), check all 4,096 two-sort tables and 1,024 cyclic samples for each of three and four sorts, seeds 230136 + sort count. Keep 0:0 and (0,0,0), with ★ = 0 and each other literal r. The open code and stopping derivation pass all 694 + 2,006 + 3,057 pairs admitting g. All 320 + 41 + 15 pairs missing the rule above fail the open site. Bounds include 64 paired head steps, 100 for the expanded code, 500,000 shared nodes and 5,000 terms per literal closure. A limit is unknown. No full formal verification.

**Next question.** Can one finite program repeatedly deliver h U whole at a declaration like Z, even after every finite preprocessing by β reduction? A single disagreement and an optional infinite play both fall short.
