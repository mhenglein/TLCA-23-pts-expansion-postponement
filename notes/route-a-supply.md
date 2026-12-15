# Can two linked calls hide both copies forever?

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Replay](../experiments/route-a-closure/supply.py) · Informal. Historical EP remains open.

**Yes for the delays, without forcing a failure.** A type X and an operation b:X→e can recurse together, hiding both copies from the [finite comparison](route-a-recurrence.md). For the paired recursion of [C053](../research/claims/C053.md), a first permanent loss in an openly typed use would already give a smaller loss with the recursion removed. The expressions using the pair can be arbitrary, even under binders. They need not normalize.

Use [D and R](../research/problem.md). Say m keeps s if every reduct of m reaches a term with R sort s in the same context. This is invariant under conversion by confluence. EP implies this for every D sorting by ordinary subject reduction and exactness at a literal sort. The converse follows from the [cofinal sorting criterion](2026-12-14-cofinal-sort.md) even allowing the sort to vary. If a D sorting does not keep s, some reduct still has D sort s and neither EP ending.

## First try to break it

Use Θ with e:e, r:r and exactly (e,e,e), (e,e,q), (r,q,e), with h:ΠX:e.X. In the [paired construction](../formal/FrontierResearch/ExtraArgument/Literal/README.md#paired-construction) substitute expressions F(X,b), G(X,b) for the two handler bodies, using its two inner calls for X,b. Its raw head computations give

    Tᵢ ⇝ F(Tᵢ₊₁,Bᵢ₊₁)        Bᵢ ⇝ G(Tᵢ₊₁,Bᵢ₊₁).

Try F = b (h X) and G = λz:F.Πk:((r→F)→e). k (λd:r.z). Thus Tᵢ reaches

    Πk:((r→F(Tᵢ₊₂,Bᵢ₊₂))→e). k (λd:r.h Tᵢ₊₁).

The **first product itself** forces the next call. This infinite run would [defeat both endings](route-a-recurrence.md#the-candidate), but the inner r→F needs F:q. Only a written product has D sort q. F is an application even after inserting the actual calls. Adding (r,e,e) permits both open outputs in R but also permits λd:r.h X at r→X for a fresh X:e. The step forcing a product has gone.

Now take N = Πk:X.b k, F = (r→N)→e and G = λk:F.k (λd:r.h N). Here N:e,q and F:e, G:F→e directly by R in h,X:e,b:X→e. At N(Tᵢ,Bᵢ), both the domain Tᵢ and the function in Bᵢ k require computation. Each direction leads to N(Tᵢ₊₁,Bᵢ₊₁). No member of any such level supplies the written first head in either direction. We need a different test.

## Supplying a type and its operation together

Use any specification with e:e and (e,e,e). Write Ξ for Γ,X:e,b:X→e. Say a pair T,B is **aligned** in Γ if it admits R typings T:e, B:T→e and, if B is a lambda, its annotation is literally T. Assume below every pair of reducts, chosen independently, there is an aligned pair of further reducts. Normal exact inputs suffice by lambda inversion.

**Claim.** If M keeps s in Ξ, M[T,B] keeps s in Γ. In particular T can be a dependent product and B can apply its argument. Treating X first can leave b outside the [simple types](../research/claims/C090.md). This claim uses alignment directly, with no further condition on sort assignments.

First choose aligned inputs, exposing a lambda for B before choosing them if possible. The alternative B can never expose a lambda. Also work below an R-sorted reduct of M. Confluence justifies both choices. Define E on raw syntax by simultaneous substitution, additionally contracting every original call b a from the inside out when B = λu:T.g. Recurse under all annotations, keeping later variables fixed.

* Plain substitution reduces to E. Substituting at a later variable after translation reduces to translating after substitution. Induct on syntax. An original b call persists and plugging into g commutes with later substitution by freshness. A new b call can need one extra contraction. Thus E respects reduction, using this substitution fact at a contracted redex.
* Translate R proofs in Ξ and any local extension, translating each local declaration too. The result has exactly the translated assignment. At X and b use the given typings of T and B. At a contracted b a the argument has exactly X, since lookup of b gives the normal X→e. Thus E(a):T. Invert B's introduction to obtain g:e under u:T, reducing its assignment to e if needed. Exact R substitution types g[E(a)/u], including newly formed calls. Ordinary applications use the substitution fact on the assigned codomain. The other rules are structural, including both formation premises at a lambda.

**Why a new call is safe.** In any local extension, for every D-typed a:X and every a ↠ a′, no reduct of a′[T,B] is a lambda. Otherwise [head standardization](../research/claims/C029.md#3-reaching-the-product-despite-arbitrary-extra-steps) gives a finite head path to one. Replay on a′ leaving X,b open. Every open head step commutes with substitution and consumes one step of this path, so the open run stops. Its endpoint still has D type X. It cannot be a lambda by generation. The only remaining way to change the head to a lambda is to stop on X or b. But X:e takes no arguments, b has types convertible to X→e, and b v has types convertible to e and takes no more arguments. None gives X. All other variable spines stay neutral even with pending arguments. This includes E(a′) since it is a reduct of the instance. For example translating λy:X.b y with T=e→e and B=λu:T.u e gives λy:T.y e. The new call y e comes from B's body proof.

Let d develop all initially present redexes in parallel. For any such D-typed m, choose one aligned pair below d(T),d(B) with translation E′. Then

    d(E(m)) ↠ E′(d(m)).

Induct on syntax. At b a in the lambda case, E(a) cannot be a lambda by the last point. Thus d(g[E(a)/u]) equals d(g)[d(E(a))/u] by structural induction, even if g applies u. Reduce d(g) to the new lambda body and use induction on a. At other applications an old redex uses the substitution fact. A non-redex cannot acquire a lambda as translated function except at b itself. T:e cannot be a lambda. In particular an already applied b has result e and cannot take another argument. A b call created by developing the function is contracted if needed. Variables use the two chosen reductions, and binders use induction.

This gives the finite synchronization directly. For any path of k single steps **from E(M)** its endpoint reaches dᵏ(E(M)) by the [parallel triangle bound](../formal/FrontierResearch/Delay.lean#L7-L19). By monotonicity of development and the display, this reaches Eₖ(dᵏ M), using one common pair per round across all copies. Lambda status stays fixed by our initial choice. By reduction compatibility of Eₖ, translate a further R sorting below dᵏ M. This proves the claim even for non-normalizing inputs.

**Boundary.** With b:X→X instead take T=e→e, B=λf:T.λz:e.f z and m=b (b (h X)). Translation creates a lambda applied to z. Developing contracts it and cannot get back to E(d(m)). Both answers still type. This refutes the comparison, not EP.

## Removing the recursion

Take F,G in Ξ with D typings F:e, G:F→e. Suppose they have aligned further reducts below any two reducts. Write M in Ξ and take the actual paired calls T₀,B₀ in Γ as above. Then

    M keeps s in Ξ    implies    M[T₀,B₀] keeps s in Γ.

Choose aligned F₀,G₀ below F,G. Given Fᵢ,Gᵢ choose aligned Fᵢ₊₁,Gᵢ₊₁ below d(Fᵢ),d(Gᵢ). Each new pair still has the cofinal alignment property. Starting at M, successively substitute F₁,G₁ then F₂,G₂ and so on, leaving a new X,b at each depth. Every finite expression Mₙ keeps s by the preceding claim, also when its syntax does not normalize.

The calculation below gives actual pairs tᵢ,bᵢ of applications with exact R typings tᵢ:e, bᵢ:tᵢ→e. The initial pair reduces componentwise from T₀,B₀ and

    d(tᵢ) ↠ Fᵢ₊₁[tᵢ₊₁,bᵢ₊₁]       d(bᵢ) ↠ Gᵢ₊₁[tᵢ₊₁,bᵢ₊₁].

The [finite unfolding theorem](2026-12-14-finite-unfolding.md#what-must-happen-in-every-finite-test) gives, after k steps from M[t₀,b₀], a path to (dᵏ Mₖ)[tₖ,bₖ]. Its visible-lambda condition is vacuous since the actual inputs are applications. Choose a further R sorting in the open term and substitute the final pair exactly. No equation between successive stages is needed.

### What would fail first?

Now also assume that any term of D sort e with an R sort in the same context has R sort e. In particular Θ satisfies this condition. Then the alignment hypothesis itself follows if **all three** expressions below keep e in Ξ.

    F               Πz:F.G z               Πj:((F→e)→e). j G

These have D sort e. In Θ a term of D sort e having any R sort has R sort e. The r case is disjoint by [generation](route-a-consumer.md#a-nonfunctional-table), and q requires the (e,e,q) rule which can use (e,e,e) instead.

Take independent reductions of F,G. If the reduced G can expose a lambda, reduce it to λz:A.g. Join A with the chosen F reduct at V by ordinary inversion. The middle test reduces to Πz:V.g, contracting the call on the bound variable. A further R sorting gives V′ and g′ with some R sorts. By D subject reduction V′ has D sort e. Invert the lambda at F→e to get g:e in z:A by D conversion. Convert the declaration to z:V′, then apply D subject reduction to g′. The retyping condition now gives both R sorts e. Thus V′ and λz:V′.g′ work.

Otherwise use the last test. A further sorting below the chosen inputs retains j applied to a reduct G′. The declaration of j is then (V→e)→e for a reduct V of the chosen F. Its function assignment can only reduce from that declaration. Thus application inversion gives G′ an R type U→e with V ↠ U. Neither depends on j, so strengthen away j. Use the first test to sort a further U′ at e. Reduce the assignment of G′ to U′→e. G′ cannot be a lambda.

Consequently, given Ξ ⊢D M:s, if M[T₀,B₀] fails to keep s then M fails to keep s or one of the three open tests fails to keep e. When at least one call occurs these are strictly smaller inputs, counting syntax trees with all definitions expanded and declarations included. Each call contains both handlers, each handler contains its entire open body with variables replaced by nonempty terms, and the fixed code has more nodes than the two new declarations and any displayed wrapper combined. A failure with no call already occurs in Γ.

The open typing matters. For the delayed example let S be a separate concrete copy of T₀. At b (h S), ordinary B₀ accepts h S by the common domain. At any finite open expansion of **only** the formal pair the expected domain of the operation ends at fresh X after repeatedly taking domain, codomain, domain. Following the same path in S always gives another product after exposure. Hence even D fails there by product injectivity. Naming both copies together restores the open typing. The result does not justify opening arbitrary private conversions.

## The exact pair at every depth

Here are details of the [fixed code and index equations](../formal/FrontierResearch/ExtraArgument/Literal/README.md#paired-construction). This part checks the stronger R requirement, since a convertible assignment of the second call is insufficient. All product formation in the fixed code uses (e,e,e). Use z = (x,x′), ρ = (p,b), D z = (d x,d′ x x′) in that notation. Here D is the pair of shifts, not a typing judgment. Put O = (Ω,Ω′), σ z = (σ x,σ′ x x′), and ρ[i] = ρ precomposed i times with D. Keep primes for second components. A star means normalize only the fixed code. **Freeze the handlers for one pair.** To build tᵢ,bᵢ, use Fᵢ,Gᵢ as the untouched templates in every handler, including hᵢ₊₁ and h′ᵢ₊₁. Handler indices count shifts. Only when passing to tᵢ₊₁,bᵢ₊₁ do we change templates.

**Normal shifts.** For fresh Z = (X,X′,f,f′), write Lᵢ(z,Z) for the pair Dⁱ z applied componentwise to Z. At zero this is (x Z,x′ Z). Given Lᵢ let jᵢ(w) = (f Lᵢ₁(w,Z), f′ Lᵢ₁(w,Z) Lᵢ₂(w,Z)). For each component, form ρ⟨jᵢ⟩ by abstracting w,w′ and applying the component to that pair. The following are normal forms after contracting the indicated pullbacks.

    Lᵢ₊₁(z,Z) = λρ. (σ z) (ρ⟨jᵢ⟩)      componentwise
    Lᵢ(O,Z)   = (λρ.J(ρ⟨jᵢ⟩), λρ.λa:J(ρ⟨jᵢ⟩).J′(ρ⟨jᵢ⟩,a)).

For the first equation expand τ,τ′ and move i shifts from σ(Dⁱ z) to its two arguments. For the second use the Ω equations, with i = 0 directly from τ,τ′. Expand J,J′, contracting the pullbacks at their bound variables. Thus Dⁱ z is z at zero and otherwise abstracts Z in Lᵢ. The O row always abstracts Z. These terms have R typings at the corresponding normalized types. Inductively Lᵢ has the two types named F and F′ of the fixed code at X,X′ and the first component. Thus jᵢ has types X,X′(f Lᵢ₁). Its two pullbacks have types L U U′ and M U U′ at the first pullback, by variable application. Applying σ and σ′ gives the result types on the first row, reducing the application of the new first component in the second type. In the O row the last arguments of p,b in J,J′ are jᵢ, and a applied to the four bound variables has exactly the required p result. This also types Ω and Ω′. The fixed U,U′,τ,τ′ use the same calculation at j₀ with a variable in place of J,J′. All these calculations compare normal types by reduction of assignments.

**Binder types.** Abbreviate the two domains of u,v by Sᵢ(z,ρ) = (σ z) (ρ[i]), with the primed component additionally applied to u. Use the normalized telescopes

    Jᵢ(ρ)     = Πz u v. p (Dⁱ z)          J′ᵢ(ρ,h) = Πz u v. b (Dⁱ z) (h z u v)
    Eᵢ(z)     = Πρ u v. p (Dⁱ⁺¹ z)        E′ᵢ(z,c) = Πρ u v. b (Dⁱ⁺¹ z) (c ρ u v).

Here p,b apply to both components of a pair. The Sᵢ inputs use ρ[i] as lambdas on the normal shifts for i > 0. Thus all telescope sorts follow by variable application, using the preceding typings. Substituting Δ,δ into ρ[i] gives the normal definitions of Δ,δ with Eᵢ,E′ᵢ in place of E,E′. The four shift equations give Sᵢ(D z,ρ) ≡ Sᵢ₊₁(z,ρ) and Sᵢ(O,ρ) ≡ (Jᵢ₊₁(ρ),J′ᵢ₊₁(ρ,u)). We only need joins of the assigned domains at application.

- In cᵢ⁎,c′ᵢ⁎ the binders are ρ,h:Jᵢ(ρ),h′:J′ᵢ(ρ,h). The bodies are h or h′ applied to O⁎, (h⁺)⁎, (h′⁺)⁎. Precomposition gives exactly the next J,J′ types up to reducing assignments, by the first S equation. They fit at O by the second. The first assignment reduces to p (Dⁱ O)⁎. The second assignment reduces to b (Dⁱ O)⁎ applied to **the first body as written**. These assignments have R sort e using the O row and the first application proof. This justifies the introductions.
- In hᵢ⁎,h′ᵢ⁎ use z,u,v at Sᵢ(z,(Δ,δ)), followed by c:Eᵢ(z),c′:E′ᵢ(z,c). The inner calls t,w are c or c′ applied to Δ⁎,δ⁎,u,v,(S c)⁎,(S c′)⁎, with S the original precomposition on ρ. Here S c has type Eᵢ₊₁(z) after reducing assignments. The primed version uses E′ᵢ₊₁(z,S c), since (S c) ρ u v contracts to c ρ[1] u v. These match the two domains from Δ,δ at Dⁱ⁺¹ z. Thus t:e and w:t→e **exactly** by the displayed Δ,δ bodies. Substituting in the open proofs gives the handler bodies Fᵢ[t,w]:e and Gᵢ[t,w]:Fᵢ[t,w]→e. These type the introductions.

For the primed handler reduce the **expected domain** in the function assignment. In J′ᵢ((Δ,δ),hᵢ), δ at Dⁱ z and hᵢ z u v reduces to Πc c′.(hᵢ z u v c c′)→e. Normalize the fixed binder types to the displayed ones. Six contractions in this last domain give Fᵢ[t,w]. Thus the expected domain reduces to Πz u v c c′.Fᵢ[t,w]→e, already the assignment of h′ᵢ by introduction. The same calculation at i+1 types its use after O. No expansion of the given argument type occurs.

Finally use stars throughout and put

    tᵢ = hᵢ O hᵢ₊₁ h′ᵢ₊₁ cᵢ₊₁ c′ᵢ₊₁
    bᵢ = c′ᵢ Δ δ hᵢ h′ᵢ cᵢ₊₁ c′ᵢ₊₁.

The h inputs at O fit by Sᵢ(O,ρ). The c inputs match Eᵢ(O),E′ᵢ(O,cᵢ₊₁) by that equation and the two c typings. This gives tᵢ:e. Put H = hᵢ O (λz.hᵢ (D z)⁎) (λz.h′ᵢ (D z)⁎). The assignment of c′ᵢ Δ δ hᵢ h′ᵢ reduces from δ (Dⁱ O)⁎ H to Πc c′.H c c′→e. Apply the last two arguments, reducing only the compared domains to agree. This assigns bᵢ the type (H cᵢ₊₁ c′ᵢ₊₁)→e. Contract the two precompositions inside H and normalize the fixed binder types to get **exactly** tᵢ→e. This direction is why we shorten the first call.

**Development check.** The top spines have only their first application initially redex-shaped. Inside the handlers the two substituted calls are normal, headed by the bound c,c′. Plugging normal neutral terms cannot create a redex at any application boundary. Structural induction, lifting both images under every binder and recursing through annotations too, gives d(Fᵢ[t,w]) = d(Fᵢ)[t,w] and likewise for Gᵢ. Reduce these everywhere to the chosen next pair. Perform the remaining head steps of the [paired recurrences](../formal/FrontierResearch/ExtraArgument/Literal/README.md#recurrences), stopping at the substituted bodies. Precomposition normalizes the next operands, since the innermost expressions ignore z. Shorten every first-component call by consuming its four initial parameters and reducing the two precompositions. These are exactly the two paths required above. In particular no fresh redex made by plugging the recursive operation into a caller has to be contracted in the same development.

## Checks and limits

Run `python3.12 -B experiments/route-a-closure/supply.py` (3.12.5). In Ξ with Γ = h:ΠX:e.X enumerate all 69,348 raw terms through size 7 over e and the variables. Literal R enumeration finds 346 terms at e or q. Four normal supplies give 2,508 translated sortings, 56 changed subjects and 372 single-step comparisons. Also check independent substitution, the development bound, delayed inputs, a case needing final expansion and the failed X→X variant. The compatible closure cap is 5,000 states.

The shared version b (h X) succeeds at eight finite depths, with the private comparison's fresh endpoint checked at each. A separate evaluator reproduces eight raw infinite-path steps of the failed attack, using opaque fixed operands. For the delayed example the script expands all fixed operands as shared syntax and checks exact R assignments at stages 0–7. It tests development at each with extra redexes inside both handlers. At all seven transitions the two expressions first obtained for F differ. Reducing the corresponding operands gives the required common next pair in all three copies of N. Limits are 128 raw and 100 expanded head iterations per call and 500,000 shared nodes. A bounded miss is unknown. The all-depth result is the informal argument.

The search still needs a first loss. Can an indispensable comparison with the private code prevent **every** sharing of the calls that would give a smaller open test?
