# Whole arguments can keep the mismatch alive

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Experiment](../experiments/route-a-closure/whole.py) · Informal. Historical EP remains open.

**Result.** A finite program in ★:★ passes the entire argument through a variable infinitely often. Its declared type repeatedly hides the required call, even after arbitrary finite preprocessing. Two copies pass every finite observation but fail ordinary typing together. A new test rules out **any** second input for this program, even with private conversions. The test needs a property of just one input.

## Test a single type

Use [ordinary D and reduction-only R](../research/problem.md) in ★:★ with (★,★,★). Fix h:ΠX:★.X and g:ΠX:★.(★→X)→★. A step takes the first weak-head product, with no reduction inside it, and continues at Z under the fresh a,d.

    T ⇝ Πa:V. g E (λd:★.a (h Z))       T ↦ Z
    m(T,U) = (h T)(h U)

An infinite run on each input to an ordinarily typed m would refute EP at λw:★.m(T,U). [Each introduction](route-a-retention.md#what-would-settle-the-problem) would need a strictly smaller introduction proof for the next call. The two runs alternate. Any reduct still reaches a first product by confluence and head standardization. By [first-product projection](../research/claims/C038.md#1-the-descent-test) this is a reduct of the old first product. Rigidity of g, a and h gives the same step to a reduct of Z. Induct on each finite prefix. The steps are deterministic, so the prefixes give one infinite run. Earlier variables may occur in Z.

Equivalently, seek **one D-sorted written product** that runs forever both at its root and at its domain. Forwards, ordinary typing gives V ≡ U. Reduce V inside the first product to a common reduct with U. The product remains sorted by ordinary subject reduction and both runs persist. Backwards, product inversion gives the two sorts and the domain comparison is identity. This also lets us start with U instead. Inverting a (h Z) gives V ⇝ Πx:A.B with A ≡ Z. Thus U exposes a product with domain convertible to Z, giving an ordinary typing of m(U,Z) under a,d. The same one-product construction now starts at U.

**One-input exclusion.** Suppose every reduct of T reduces further to some N with free variables filled by terms having a head redex, that is, a lambda applied to at least one argument, possibly with more arguments pending. Require N itself to have an ordinary sort in an open context with h,g fixed, and to have a β-normal form. Allow different fillings at different occurrences. They need no typing and need not agree with one another. Fill capture-free. Then T cannot be either input of a successful attack. This also excludes its entire conversion class by confluence.

* Apply the hypothesis **after** the domain join above. Every reduct of that written product is still a written product with both runs. In particular the filled term itself has product root. No filling is a product, so N = Πa:C.B already. The open call m(N,C) types by product inversion using the literal open domain C. No comparison with the old U is needed.
* More generally start with any **open** D typing of m(A,B). The first product of A is already forced by application. Its open head steps commute with filling. A redex-headed image cannot supply the required g spine, lambda, sort, bound variable, h or h Z. Hence a step of the filled A comes from a step of A itself, to an open Z with the corresponding residual fillings. Distinguish occurrences before copying. Each beta step copies the same choices when it copies an argument. Fresh binders and the head redex of each image persist.
* The calculation above gives a new **open** D typing of m(B,Z). Weaken to include earlier fresh names in order. Repeat. This reflects both infinite runs without reflecting conversion through a substitution. A normal form of N now gives an infinite descent into proper subterms by persistence, impossible.

This works with new free variables at each finite cut. It does not require a shared open derivation of a comparison between two implementations. Erasing all sorts to ★ also preserves the ordinary premises and the displayed steps. For instance, in z:★ a literal filling h ★ creates the step at Πa:(★→★).g ★ (λd:★.a z). Both runs matter. For N(q) = Πa:(q→★).g ★ (λd:★.a (h q)), a filling can start an infinite run at q. The domain q→★ stops at once. In the proof the second run forces the needed open product for the next step. Both controls are in the experiment.

**Use with recursion.** Write d for a complete parallel development. For a sequence of tuples of redex-headed calls sᵢ suppose d(sᵢ) ↠ Lᵢ[sᵢ₊₁] componentwise using open layers Lᵢ. For each finite n compose the first n layers leaving the last calls as variables. If the first component is openly D-sorted and weakly normalizing for every n, it passes the exclusion. Indeed after k parallel rounds from the first call, [finite unfolding](2026-12-14-finite-unfolding.md#what-must-happen-in-every-finite-test) gives a further reduction to the k-fold development of the open composition at n ≥ k, filled by sₙ. Subject reduction and confluence preserve its two open properties. The same proof works with an extra open expression around the calls when the composed expression has the two properties. A finite expansion of the caller's **conversion proof** is unnecessary.

## A fresh mismatch every second step

First try I = λx:★.x, J = ★→★ and

    P(X) = Πa:(X→★).g ★ (λd:★.a (h X))
    f(X) = λl:J.Πa:(X→★).l (g ★ (λd:★.a (h X)))
    K = λf:J→★.λz:f I. Πa:(f I→★).g ★ (λd:★.a z).

At K f(X) (h P(X)) the supplied z has type P(X). Its declaration f(X) I reaches a product with body I (g …) at weak head. A further internal step is needed for P(X). Make this recur with [C018](../research/claims/C018.md) at type type(K)→★, operator λY.λk.k f(Y k) (h P(Y k)), applied to K at the end. The body of the outer domain is ★, so two copies fail the comparison immediately against g. A search down domains alone would miss this.

### Make all finite observations agree

Use the following two constructors with A:★, D:A→★, z:A. Parentheses on their parameters denote textual substitution. All binders are fresh.

    V          = Πb:A.D b
    R(t)       = g (D z) (λd:★.t z)
    P(A,D,z)   = Πa:V.R(a)
    C(A,D,z)   = λw:P(A,D,z).g (R(h V)) (λd:★.w (h V))

P has sort ★ and C has type P→★. Use two parameters k,l with these types

    k : Πf:J→★. ΠD:(f I→★). f I→★
    l : Πf:J→★. ΠD:(f I→★). Πz:f I. k f D z → ★.

Their final values K,K′ abstract f,D,z and return P(f I,D,z), C(f I,D,z), respectively. For X:★ and B:X→★ put

    U = P(X,B,h X)                  G = C(X,B,h X)
    F = λr:J. Πa:V. r (R(a))        using V,R at (X,B,h X)
    args(X,B) = F, G, h U.

Here F I reduces to U, stopping first with r replaced by I. Thus k and l can take args(X,B), joining domains even in R. For the two simultaneous calls below, set X=Wᵢ₊₁ and B=Bᵢ₊₁ in F,G,U.

    Wᵢ ⇝ K  args(Wᵢ₊₁,Bᵢ₊₁) ⇝ P(F I,G,h U)
    Bᵢ ⇝ K′ args(Wᵢ₊₁,Bᵢ₊₁) ⇝ C(F I,G,h U).

**Finite implementation.** In the [paired C053 code](../formal/FrontierResearch/ExtraArgument/Literal/README.md#paired-construction) append k,l to the c,c′ binders of Δ and δ. Their respective last bodies become ★ and (a c c′ k l)→★. Append k,l also to the two handlers. Use X = T k l and B = B_old k l for the two old calls within those handlers. Return k args(X,B) and l args(X,B). Apply both final calls to K,K′. The second handler's expected domain computes by the first handler on the same arguments. Δ and δ give the two open assignments of X,B, and the original four shift equations are unchanged. Thus Wᵢ has R sort ★ and Bᵢ has R type an arrow to ★ with domain joining Wᵢ, by the [same shifted application calculation](route-a-retention.md#a-loop-that-passes-every-finite-observation). The 2i+4 prefix contractions stop before the two new parameters. At uses of Bᵢ only domain joins are required. Head computation consumes the original shifts and the two parameters, then K or K′.

Abbreviate the four domain positions as follows, using F,G,U at X=Wᵢ₊₁ and B=Bᵢ₊₁. Each arrow here takes the domain of the first product.

    Wᵢ  →  Yᵢ = Πb:F I.G b  →  F I  →  Vᵢ = Πb:X.B b  →  Wᵢ₊₁.

The actual run is Wᵢ ↦ U ↦ Wᵢ₊₁. The first step receives the whole h U through z. The next uses h X directly. The first product of F I hides g. In contrast U has g already written.

**Comparison.** All four positions and U have the same tree at every finite depth. Expose the weak head at each node, inspect both children of binders and all arguments of variable spines. Domains stay in the family. The bodies at a variable t expose g with a first argument again of the body form, now at h applied to a member of the family. The second is λd:★.t (h member). The initial t is the bound variable. This is mutual induction on depth using the displayed P,C equations, including the step through I.

Nevertheless m(W₀,W₀) needs W₀ ≡ Y₀. In fact any two positions of opposite parity in the four-position sequence are inconvertible. One is always a written product, Y or V. The domain of a common reduct is a strictly smaller common reduct of the next two positions by projection. Parity stays opposite. This proves failure of D without any bound on conversion.

### What survives arbitrary preprocessing?

Normalize the eight operands and head of each call separately before application. Denote the two resulting calls by sᵢ. Use the [normal shift calculation](route-a-supply.md#the-exact-pair-at-every-depth) with the two extra parameters. The new telescopes are normal on neutral a,c,c′,k,l. The new handler bodies are normal with neutral inner calls, since k,l,r are variables. K and K′ themselves are normal. Thus each sᵢ starts with a single redex, at the first application to Δ. Its development followed by the remaining head steps reaches the two calls K args and K′ args before consuming K or K′. Normalize the next operands individually. Precomposition ignores the shifted first pair of binders in the bodies, so these operands reduce to the required next normal operands by the same shift equations. This gives d(sᵢ) ↠ L[sᵢ₊₁] for the open pair L(X,B) = (K args(X,B), K′ args(X,B)).

All finite open compositions of L have D types ★ and an arrow from the first to ★, starting in X:★, B:X→★. This is ordinary substitution. They normalize. Given normal inputs X,B, contract the two operators, F I and the identity under its product. The new calls of B apply it to the normal neutral h X. For a neutral B, B (h X) is then normal. For a lambda B, contract the application after normalizing its body. The substituted normal neutral h X cannot create a redex. Do this first inside U and G. Then contract the applications of normalized G to h U, again with a normal neutral argument. This constructs normal outputs by induction. Hence **no second input whatsoever** can complete this attack with Wᵢ, by the one-input exclusion. For Uᵢ the next step already gives Wᵢ₊₁. An active convertible copy gives a convertible successor by projecting both runs to a common reduct.

There is also a positive statement about the mismatches themselves. For each finite reduct S of W₀, apply the unfolding argument after joining S to the separately normalized start. Continue to the **normal open composition** of n layers filled afterwards by sₙ. Inside each layer the continuing argument under h is literally the next first component, after the intermediate U. Normalizing the open layers never opens the final variable X. Thus after 2n steps the remaining computation starts at the untouched first call of sₙ. This is a consequence of the development bound, stronger than the existence of some common reduct.

Even the [single source edit](route-a-retention.md#eliminate-a-class-of-programs-before-searching) applied to S leaves infinitely many mismatches. Here are details to control residual copies.

1. Mark the outer lambda of the final K argument. In a raw reduction keep the label on every copied binder and discard it on contracting that binder. Ordinary reductions lift step for step. For confluence and development one can encode a label on annotation A by c A with c a fresh free variable. The only steps inside c A are steps of A, and substitution commutes with tagging because c is fixed. No conversion of c A to A or typing of the tagged program is assumed. Run the **whole** join and unfolding argument with labels, starting with marked K also in each sᵢ. The one-layer calculation passes k unchanged to both next calls. When a current K contracts its own label disappears, but the continuing copy under h is sᵢ₊₁ with its own marked argument. At depth n the last substitution inserts the marked sₙ after open normalization. This gives an explicit path from the labelled S to an endpoint with the required intact K. The marked lambda is normal and has only fixed free names.
2. Replay the path from S to the filled composition on its edited copy, outside binder domains only. Erasing all domains commutes with substitution. A step there can be omitted, as those fields are only copied or discarded. Every surviving marked K outside domains at the endpoint still has its **exact** fields. It came from an intact K outside domains in S. Its only selected product uses z declared at f I and already has this same input, so the edit leaves it unchanged.
3. Follow the selected arguments through the finite prefix, grounding earlier binders as in the edit. This path never enters a binder domain. It reaches the same remaining computation up to erased domains, with every needed K intact. At every subsequent outer step the domain is therefore Πb:F′ I.G′ for the supplied F′,G′. The body of the product in F′ still starts with its bound r. The first product of F′ I has body headed syntactically by an identity redex. The actual argument under h still exposes a product with body headed by g.
4. Project these observations back through the replay. At each step first-product projection and the rigid body path put the later selected argument below the earlier one. If an earlier visit were aligned, its edited domain would be a written product whose own domain reaches the actual argument by weak head. Every product reduct of that inner domain would then have g already exposed, by projecting through the argument's first product. The later hidden product contradicts this. Thus all sufficiently late outer visits miss the path. No assertion about the first n layers is needed.

## Ordinary inputs forcing arbitrarily long finite runs

Reindex for this section only. Let Xⱼ enumerate W₀,U₀,W₁,U₁,… and Yⱼ enumerate the original Y₀,V₀,Y₁,V₁,… in the same order. Write zⱼ=h Xⱼ₊₁, vⱼ=h Yⱼ. The definitions above give

    Xⱼ ⇝ Πa:Yⱼ. Rⱼ(a)          Rⱼ(a) = g (Dⱼ zⱼ) (λd:★.a zⱼ)
    Yⱼ = Πb:Aⱼ.Dⱼ b             Aⱼ ↠ Xⱼ₊₁
    Dⱼ b ⇝ g (Rⱼ₊₁(vⱼ₊₁)) (λd:★.b vⱼ₊₁).

For even j use Dⱼ=G, for odd j use the next B. Set Yⱼ⁰=Yⱼ. Obtain Yⱼⁿ⁺¹ by exposing the displayed body under the product and replacing only the Yⱼ₊₁ in the second argument by Yⱼ₊₁ⁿ. These are actual reductions. Then m(X₀,Y₀ⁿ) has ordinary typing. Inside the outer lambda, each of n pairs of displayed steps forces two further calls irrespective of the chosen assignment reductions. One more call from Xₙ reaches the final Yₙ⁰. There the assignment Dₙ zₙ already has R sort ★. Opening it voluntarily continues the play.

**Finite R proof.** Simultaneously sort Yⱼⁿ and Rⱼ(h Yⱼⁿ) at ★. For the base use the shifted calculation above. Write i = ⌊j/2⌋. At odd j, Bᵢ₊₁ has an R arrow to ★ with domain joining Wᵢ₊₁. At even j, G has R type U→★ and F I reduces to U. In either case Aⱼ has R sort ★. Both an arbitrary b:Aⱼ and zⱼ:Xⱼ₊₁ therefore give Dⱼ b:★ and Dⱼ zⱼ:★ by joining domains. The former forms Yⱼ. Now vⱼ zⱼ has assignment Dⱼ zⱼ, so the latter sorts the lambda's body assignment in Rⱼ(vⱼ). For the successor, in the new body b:Aⱼ, reduce its assignment through Xⱼ₊₁ to the next product. Apply to h Yⱼ₊₁ⁿ by reducing the product domain. The result Rⱼ₊₁(h Yⱼ₊₁ⁿ) is sorted by induction. Introduce the lambda and reduce g's expected domain to the new one. This sorts the new Y. The same calculation with b replaced by zⱼ sorts the assignment of (h Yⱼⁿ⁺¹) zⱼ. The assignment is below Dⱼ zⱼ by the displayed reductions. This forms the lambda in Rⱼ and supplies the last g application. Consequently the outer lambda on m also has a direct R proof. No appeal to R subject reduction is used.

## Checks and scope

Run `python3.12 -B experiments/route-a-closure/whole.py` with 3.12.5. The 341 open controls reflected 1,252 steps under independently filled occurrences. Three negative controls cover missing open typing, a literal whole argument and a proposed extra type parameter. In the last, a z and a ((λx:★.x) z) agree by β. Using an independent tag for z only at visible whole sites changes one receiving domain from ★ to that tag under a lambda and breaks conversion.

The simpler C018 version checks five stages, 167 one-step alternatives (deduplicated at each of three starting points), and 668 later mismatch checks with and without the edit. The paired version expands the definitions, checks eight stages, 14 development transitions both plain and marked, both open R bases, three domain stops, eight normalized open pairs, 64 projections and 12 observation comparisons through depth 11. The 17 finite runs force 1,3,…,33 transitions before the indicated stop, 289 total. An earlier count of pairs omitted the last call of each run. The code checks the shapes and the operand typings. The unbounded arguments and reconstruction of the finite R proofs are informal. Limits include 96 and 100 head steps, 5,000 literal closure states, 300,000 inference cache entries and 500,000 shared nodes (325,801 used). An early unrestricted cache stored irrelevant declarations and was stopped. The checker now retains the transitive dependencies at their original indices.

**Next test.** A surviving program must resist the open cuts on **both** inputs. Can a finite typed computation require an essential conversion within one such input that no normalizing open expression can retain? A difficult comparison only between the two inputs cannot suffice. Other ways of failing EP remain open.
