# Three provisional arguments for expansion postponement

13 December 2026 · [Review mandate](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/85) · [A075](../research/approaches/A075.md). Attribution is by investigation. These are mathematical proposals and tests reported by the respective investigators. The reader should treat each as **unverified** except where a checked claim is linked. The examples and counts from their exploratory runs are recorded for replication. They are not part of the formal gate.

Use [the historical direction](../research/problem.md). R reduces assigned types without a sort premise. D also allows conversion to a sorted target. An expansion to T requires two R premises, m:B and T:s, with T ↠ B. Write →β for one compatible contraction and ≡ for conversion. All declarations below are fresh, and omitted weakenings are understood.

## Diagonal repair

[Issue 74](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/74) studies [Q014](../research/questions/Q014.md), with ★:★ and the single rule (★,★,★). These reductions would concentrate the difficulty in a normal subject with just five nodes. They do not supply a failing context.

### Five nodes and a dependent change

From a [direct call](../research/claims/C029.md) get x:A ⊢R b:B, a sorted Πx:A.B and a:X with A ↠ X in a common prefix. Add h:Πx:A.Πy:B.★. Write

    C(x) = h x b                  J = C(a)
    E = (λx:A.C(x)) a             I = h a ((λx:A.b) a)
    S = (λx:A.★ → ((λy:A.C(y)) x)) a
    W = (λx:A.★ → C(x)) a.

C(y) means the whole body renamed, including b. I and E are R-sorted and each contracts to J. A typable reduct of J gives a typing below b[a/x] by rigid-head inversion and thinning h. Conversely ordinary uniqueness in the diagonal system lets a recovered assignment be joined to B[a/x] for application of h a. This step needs only a domain join, with no sorting of the join. Every common reduct of I and E is below J since I retains head h and E must contract at the root.

S contracts to W or to ★ → E. Both contract to ★ → J. All but the final corner have an R sorting by construction. For g:W, consider η(g) = λd:★.g d. Any R typing uses a sorted body assignment under d. Every product reached from W lies below its first product ★ → J by [factorization](../formal/FrontierResearch/TwinStream.lean). The assignment of g d is therefore a reduct of J up to weakening. [Thin.drop](../formal/FrontierResearch/Thin.lean#L118-L131) removes d and g. Conversely given J ↠ D with D:★ in R, assign ★ → D to g and introduce the lambda. The proposed equivalence keeps the precise subject, including its annotation.

For a dependent test declare k:Πz:S.(★ → E) → ★. The two types

    Πz:S.(k z ((λw:S.η(w)) z) → ★)
    Πz:S.(k z η(z) → ★)

differ by one internal contraction. The product exposed on the second path out of S sorts the open eta expansion. Specializing at g by S →β W gives k g η(g), already normal. It needs exactly the preceding repair. With A = (λs:★.★) ★, a = v:★, b = x and B = ★, one gets J = h v v, which works. The old assignment ★ → E for g is lost. Losing that particular assignment is insufficient. The five-node subject, the seven-node application of a unary variable to it and this nine-node dependent use count different expressions. Minimality proposals below five or seven must account for every short annotation. The verified [C047](../research/claims/C047.md) lower bound is for assignments of applications.

### Earlier fork and objections

An earlier test uses P = (λw:V.f w) z, Q = f z at V:★, f:V → ★ and z:V in R. For an R-sorted reduct R₀ of P ask for a typable common reduct of R₀ and Q. The proposed two-contraction bound separates four cases. Contracting the outer redex already gives a reduct of Q. If f w survives, drop w from the function typing and join the two domains. If z is unchanged use exact substitution. If f was a literal lambda its original annotation reduces to V and can reproduce the surviving branch. The remaining case must expose a lambda, use it, and change z.

The three-contraction proposal sets F = λx:A.b, T = Πx:A.h x (F x), T′ = Πx:A.h x b. Use g:T′ and u:I, V = I → T and U = E → T. Put

    M(w) = Πk:((★ → I) → ★). k (λd:★.(w u) a)
    f₀ = λw:U.M(w)        v = λt:I.g
    f = id_(V→★) f₀       z = id_V v.

The competing path contracts both identities and f₀ w. If the outer application survives on both paths, sorting its common annotation requires a sorted common descendant of I,E. If it contracts, inversion of M(v) and its reducts must extract a sorted result below J. This last argument needs an exhaustive residual analysis. A suggested positive case when S and an R-sorted replacement Y expose products with literally identical bodies uses a variant of [C031](../research/claims/C031.md). It cannot be applied just because the bodies are convertible.

### Refinement to one fixed identity

Let H(z) = ★ → z, D(z,b) = Πk:(H(z) → ★).k b → ★ and idᵃ = λx:a.x. Define the following closed types.

    T = Πz:★.Πy:H(z).D(z,λd:★.y d)
    U = Πz:★.Πy:H(z).D(z,λd:★.(id_(H(z)) y) d)
    r = λz:★.λy:H(z).λk:(H(z) → ★).λp:k (λd:★.y d).★
    P = T → U       Q = T → T       v = idᵀ

U →β T by an internal contraction. T is normal with r:T and v:Q. Reduce the assigned domain of idᴾ from P to Q to type idᴾ v:P. The proposed test fixes this one contraction idᴾ v →β v independently of the instance. The outer identity uses a reduced assigned domain.

With E,W,J as above in Δ use L = D(E,λd:★.(id_(H(E)) g) d). For a single hole x:P take

    C(x) = ΠΔ.Πg:W.Πp:((★ → L) → ★).p (λt:★.(x r) E g).

The telescope closes the instance. x r has type U, so C(idᴾ v) sorts by exact substitution. In C(v), full head computation exposes k (λd:★.g d) in an annotation. The proposal is that any sortable reduct forces the same eta test even when head computation is incomplete. **Checks still required.** Follow all reductions in the telescope and in E. Transport typings from reduced declarations back to the original R-valid prefix. Before the last application contracts, invert every possible intermediate introduction and result type. Thinning only applies after establishing independence. Replacing the eta expressions in T,U by y and its identity application respectively removes the issue. In that control k g can be typed by a raw join. A proof for exact inputs alone also misses the distinction between P and Q.

### A redex in the annotation of an unused parameter

A further proposal fixes a smaller exact call. Keep H and D from the preceding construction and now take

    r⁺ = λz:★.λy:z.λk:(H(z) → ★).λp:k (λd:★.id_z y).★
    r₀ = λz:★.λy:z.λk:(H(z) → ★).λp:k (λd:★.y).★.

The only redex in r⁺ is (λp:z.p) y inside the annotation of the unused fourth binder. At that site y has exactly z. The respective introduction types have prefix Πz:★.Πy:z and bodies D(z,λd:★.id_z y) and D(z,λd:★.y). The latter is normal. In the previous fixed example inversion also predicts that v admits only Q and r only T. Every proper reduct of (idᴾ v) r loses U. This observation about assigned types alone cannot refute EP.

Use the same Δ,E,W,J as before. Now g ★:J. Set

    A = D(E,λd:★.id_E (g ★))
    B(f) = ΠΔ.Πg:W.Πq:((★ → A) → ★).q (λt:★.f E (g ★)).

After specialization the inner identity must use E →β J on the assigned input side. It retains output E, which sorts the displayed annotation in the source. The proposed implication from sorting a reduct of B(r₀) to sorting a reduct of J must cover every reduction of r₀ E (g ★). Before its last head contraction the assignment under the t binder must sort. After that step the p annotation must sort directly. Both should force an introduction of λd:★.g ★. Check all intermediate annotations and the return along the original telescope. The normality of the small lambda gives no such context transport on its own.

A control takes E = (λs:★.★) ★, W = (λs:★.★ → ★) ★. Here J = ★ and recovery succeeds despite the unavailable original assignment. For a **closed** normal annotation the empty starting family in [C010](../research/claims/C010.md) suffices for preservation. The family of such annotations is stable under substitution and reduction. The locally bound z in the proposed test need not remain normal under later substitution. The implication for this one exact open annotation remains unverified.

## Terminal results

[Issue 75](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/75) studies [Q041](../research/questions/Q041.md). Keep the entire quantification over ordinary argument lists and variable maps of [C043](../research/claims/C043.md). Ask for a lambda-free reduct only at stopping points which can reach a product. Here are the proposed special cases in ★:★.

### Fixed and variable endpoints

Take Y = ΠX:★.X → X, h:★ → ★ and P = Πf:Y.h (f ★ (f ★ ★)). For A ↠ P, Γ,x:A ⊢R b:B, Γ ⊢R a:L with A ≡ L, seek Γ ⊢R b[a/x]:V for some B[a/x] ↠ V. The variable version replaces ★ in the two calls by a fixed Z:★ and the last argument by z:Z, using j:Z → ★ and P′ = Πf:Y.j (f Z (f Z z)). The proposal includes expansions of P and P′, where the intermediate type parameter need not be fixed during reduction.

For a concrete challenge take

    k : ΠX:★.(★ → X) → X → X
    d = λX:★.λv:X.k X (λt:★.v) v
    D = (λu:★.★) ★       E = (λu:★.u) D       R₀ = (λu:★.u) ★
    A = Πf:Y.(λX:D.λj:X → ★.λz:X.j (f X (f X z))) E h ★.

Although D ↠ ★, the variable X under that binder does not reduce to ★. Retain both occurrences in X → X. After substitution E → E can reduce to D → R₀, with incomparable inputs. Similarly d E reaches λv:D.k R₀ (λt:★.v) v. Join the two assigned domains to ★ separately when applying, preserving R₀ as the result. Sorting an arbitrary common reduct is not justified.

The proposed induction marks the supplied functions and records all surviving argument occurrences as separate fields. Under relative substitution require evidence at every earlier depth. For a contraction inside a supplied template relabel the selected occurrence, replay the path and update its surviving copies from the inside outward. For example (λr:C.r (r (r ★))) (λx:★.p x), C = ★ → ★, has one initial p but endpoint p (p (p ★)). If p decodes to λv:★.g (λt:★.v) v, contracting p x before duplication gives seven copies of a consumed template and eight leaves, still at depth three. Fields must be typable in the actual scope. Invert down to the field and use thinning through fresh binders. If a product-typed field forms a redex with another template, combine the two, discard erased annotations and copy surviving fields separately. For Y the intended normal assignments are Y, Z → Z and Z, with ★ in the first example. Ordinary uniqueness can restore those assignments after some R typing has been obtained.

**Unverified obligations.** Prove that the simultaneous replacement commutes with substitution even at a boundary of two templates. Prove projection, product inversion and formation with the actual scope of each field. The cumulative depth condition is needed to avoid assuming the conclusion at the current depth. In the initial variable-map case the old h stays a variable by [Keeps](../formal/FrontierResearch/BareResult.lean#L80-L93). A later substitution for a freshly bound parameter is a different operation. The investigation reported 179 projection checks, 16 intermediate typings, 256 independent four-copy choices and 512 competing paths. A later six-copy test reported 4,096 choices including 3,072 unequal domain and result choices. These are finite controls without an archived executable here.

### Lower-depth recovery for a computed type

For d:Y put T(d) = d ★ ★. A stronger proposal covers

    k : ΠX:★.X          h : ΠX:★.X → ★
    P = Πf:Y.h (T(f)) (f (T(f)) (k (T(f)))).

The reason to single out T is independent of the marker induction. For an ordinary d:Y, the open term d X v:X in X:★,v:X cannot reach a product by subject reduction and generation. Substitute ★ for both new variables. All images are variables or ★. They cannot reach lambdas or products. [NeutralImage.product](../formal/FrontierResearch/NeutralImage.lean#L75-L89) therefore rules out a product reduct of T(d). This permits internal lambdas and divergence.

Suppose lower-depth evidence gives R sortings of the actual surviving copies T₁,T₂,T₃ below T(d) and d:Y where needed. In h T₁ (d T₂ (k T₃)) join T₂ and T₃ only for the input of d T₂. Its result retains T₂. Then join T₂ with T₁. If the partial function itself changed, ordinary functionality gives a convertible product assignment. Join that product first. The formation of a surrounding Πv:T₁.T₂ needs the two R sortings themselves. Neither application needs a sorting of the join. A fixed surviving T₃ can replace a convertible assignment in the C031 argument because it is R-sorted and cannot reach a product. This assumes the recovered endpoint is independent of the newer binders. The 4,096 configurations above included 77,830 reported reduction edges counting repetitions. The missing part is the invariant that recovers those actual components at smaller depth under each later substitution.

### A family of sorted results

A subsequent proposal in the same investigation extends the fixed nonproduct of C031. In one R-valid Γ let each E in a family F have R sort ★. Whenever E reaches a product require **some** path E ↠ Πx:L.E′ with E′ in F independent of x. Given A ≡ E and X ↠ E, a:X in R should then suffice for the preceding substitution conclusion. No sorting of the displayed product is assumed.

Relate assignments by equality, by replacement with a convertible member of F, or by keeping a product domain and relating the bodies under weakening. At a whole replacement use its sorting for formation. In application, a replacement for a product exposes the required Πx:L.E′ by confluence. Join just the argument and L. Independence makes the substituted old result convertible to E′. This suggests induction on the derivation, with no recursion on F. Verify substitution stability of the relation under later binders before using this argument. In particular one may not assume every convertible endpoint has an R sorting.

For T(d) = d ★ ★ and U(d) = d ★ (Πv:T(d).T(d)), d:Y in D, the proposed dichotomy is that if U(d) reaches a product it reduces to ★ → ★. In the open context X:★,v:X, d X v:X cannot expose a product by ordinary subject reduction. Neither image X ↦ ★, v ↦ Πv:T(d).T(d) reaches a lambda. By [product reflection](../formal/FrontierResearch/NeutralImage.lean), a product after substitution must come from v. Then d X v ↠ v and hence T(d) ↠ ★. To test real nesting use the identity I:Y and the independent d above. V = I ★ (Πv:T(d).T(d)) exposes an arrow returning T(d), whose normal form k ★ (λt:★.★) ★ contains a lambda. F = {V,T(d)} is the suggested control. Reported reduction counts for the two-function case are 432 terms including 144 products. The next case Πv:T(d).b v depends on the actual argument. The proposed family condition does not cover it.

## Finite obstruction and the missing column

[Issue 76](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/76) audited the two pointwise claims. The lead checked the following parts in Lean in [C051](../research/claims/C051.md). A normal auxiliary expression N in an extension of any valid prefix can transfer all its possible R sorts back to A. No claim of convertibility is needed. The product proof must run the second induction on the old dependent premise, with its original domain. Thinning is needed even when a marker declaration has no term of its type in the original context. The condition e:u, (t,u,v), (q,e,w) for each (s,q,t) is sufficient. It suffices even to use the disjunction with C050 at the two finite triggers.

In a [full C047 table](../research/claims/C047.md) the original table is extended by e:e and (p,e,e) for every old p, then fresh q,r with exactly r:r and (e,e,q), (q,e,e), (r,q,e). All second inputs and product outputs have the column. **The r entry is absent.** No rule returns r or takes it as second input. An expression at r must be a variable or the literal r, by generation and inactivity. In particular its only reduct is itself. This is the exceptional case in the ordinary proposal for moving binders. C051 proves a general form using inert sorts, including full contexts with q and r. The EP, Pair, H, S and Call equivalences are pointwise. They give no witness of failure.

### The additional fork proposal

The following step is separate from C051. Assume [PairWitness.Test](../formal/FrontierResearch/PairWitness/Fork.lean#L31-L39) in that very extension. For any typed direct call, inversion gives under z:A a typing b:B, a sorted Πz:A.B, and a:L with A ↠ L. Write p,d for the input sorts. If p = r, A is normal and exact R substitution works. Otherwise (p,e,e) holds and d cannot be r. Form the checker h:Πz:A.Πw:B.e. Write

    t = h z b        I = h a ((λz:A.b) a)       J = h a (b[a/z])
    V = Πw:e.I       U = (λz:A.Πw:e.t) a.

Reducing both assigned domains to L gives I:e. We also have t:e in the open premise. Form V:q using (e,e,q), and U:e using (e,e,e) and (p,e,e). The step I →β J is one compatible step. The [fork lemma](../formal/FrontierResearch/PairWitness/Fork.lean#L67-L80) should recover an R-sorted reduct of J. The rigid h preserves the last argument. Invert and [remove h](../formal/FrontierResearch/ContextForce.lean#L12-L20) to get Call. Conversely EP gives the test by necessity. The special point to check is that the old [calls construction](../formal/FrontierResearch/PairWitness/Calls.lean) assumes a whole column and tests an extension. It cannot simply be invoked unchanged inside an already extended table. The proposed stronger implication also allows inputs already containing q,r.

### Controls against exact matching and counting contractions

* Take old e,b,c with e:e, b:e, c:b, c:e and all (p,e,e) plus (e,b,e). In its full extension put D = (λz:e.b) e, A = Πv:e.D, Fᵢ = Πv:e.i and a = λv:e.c. The only R assignments of a are F_b,F_e. Neither reaches A, while A ↠ F_b. Let I = (λh:F_e.h e) a and t = g e under g:A. The fork inputs hold. U = (λg:A.Πw:e.g e) a has exactly four reducts including itself. The two applications cannot have sort q. The other two are Πw:e.a e and Πw:e.c. Both have sort q using a:F_e or c:e. A new introduction repairs the loss of the old exact assignment.
* Earlier dependent candidates reported minimum repairs of two and four contractions. The latter needs a redex created by substitution in an open annotation. One copy can change without the other copy changing. A proposed induction allowing closed annotations normalizable by earlier permitted contractions has no known stability proof for arbitrary open substitutions.
* The strongest proposed positive control requires one outer contraction and two disjoint three-contraction repairs. Its full recipe follows so that the proposed minimum can be challenged. Use old e,b,c,d,i,n,s,l,a with axioms e:e, b:e, c:b, c:i, d:b, i:e, s:e, l:e. Give every old p the rule (p,e,e) and add (b,b,b), (e,b,e), (s,b,e), (i,b,n), (b,n,e), (b,l,a), (b,a,e), (e,l,e). Use the full fresh extension. All variables are declared in dependency order.

```text
F = Πv:e.e                L = λv:e.e            j : Πg:F.Πx:d.b
D = Πx:d.j L x            t : D                 k : Πy:D.D
D⁺ = (λv:D.D) t           Q = Πu:D.b            C = (λv:D.Q) t
Z = Πm:C.Q                w = λu:D.c            f = λm:Q.λy:D.m (k y)
p : Πz:Z.Πy:D.z w y       h : ΠY:b.Πv:Y.Πg:F.b   δ : s
```

For z:Z, y:D⁺ write the following abbreviations.

```text
O = z w y                 T = (λv:O.O) (p z y)
H = Πv:O.b                B = Πg:(Πv:T.b).b
M(z,y) = (λX:B.X (λv:O.O)) (λg:H.g (p z y))
P(z,y) = Πv:M(z,y).h M(z,y) v L
A(z) = Πy:D⁺.P(z,y)       Test(z) = Πu:δ.P(z,t)
J : Πz:Z.Πg:Test(z).b     S : Πz:Z.Πg:Test(z).J z g
K : Πz:Z.Πg:Test(z).l
X(z,x) = λu:δ.x t
B₂(z,x) = Πv:J z X(z,x).P(z,t)
Y(z,x,y) = λu:δ.y (S z X(z,x))
Body(z) = Πx:A(z).Πy:B₂(z,x).K z Y(z,x,y)
U = (λz:Z.Body(z)) f
```

The input f has assignment Πm:Q.Q below Z. After substitution each distinguished M(f,y) can reach N(y) = (λv:O(f,y).(λv:D.w (k v)) y) (p f y) in three steps. This expression has sorts b and i. Replace the domain M of each P by N, leaving the copy under h alone. The resulting P′ retains b and gains n. The b sorting permits λu:δ.x t at the new Πu:δ.P′(t) by (s,b,e). Reduce the assigned domain of J f to this new product. Repeat for Y. The n sort permits both enclosing domains at e by (b,n,e), yielding the outer q. Replacing D⁺ in the right input by (λv:D.D) (k t) gives an incomparable input with a common reduct.

The proposed lower bound relies on excluding every other formation, including contractions before duplication. For the first domain A to have e, P must reach n. For the second product to have e with fixed last sort l, its domain must also have e, forcing its own P to reach n. Both copies of M would then need i. In the proposed variant add (i,b,i) and h₀:Πu:D.Πv:c.Πg:F.b and take w = λu:D.Πv:c.h₀ u v L. The permanent lambda L excludes a bare reduct, while the two alternative sorts remain. The claim about all shorter paths and the variant remain provisional. None of these examples shows failure on every reduct.

## How the questions interact

The [shared substitution release](compatible-substitutions.md) in issue 82 recovers a fixed body involving x a when the inner proof passes its replay condition. Its follow-up asks about a second abstraction, including λy:e.z y becoming λy:e.a y. In issue 74 the operation η(g) has the same syntactic shape. The proposed obstruction sits in the sort of the repaired result, and a rigid external k can require this sorting. A change in an unused annotation is therefore worth testing even with an exact inner argument. In issue 75, T(d) offers a different sufficient starting point only when the actual smaller copies have been R-sorted and stay independent of newer binders. Neither proposal supplies a decreasing measure for the second abstraction.

The [three-node question](../formal/FrontierResearch/ExtraArgument/Early/README.md) in issue 83 concerns all R-valid prefixes of Θ and the newest declaration x:U. The earlier prefix may affect those declarations. An ordinary typing of λd:r.x calls for a q-sorted **reduct of U in that prefix** to obtain an R typing. Reducing annotations and forgetting their dependencies cannot establish this. The fixed one-sort test in issue 74 only addresses Q014. The equivalence to the universal problem uses the larger fixed Θ, including its fresh sorts.

## Boundaries of the evidence

At the first handoff the next tests were independent. In issue 74 verify the entire identity reduction under arbitrary changing telescopes. In issue 75 prove the indexed substitution property where a product result depends on its argument. In issue 76 verify the fixed-table fork without assuming the missing column entry. The later results and their distinct evidence are recorded below.

## Later refinements on 13 December

The following proposals from the diagonal and terminal investigations are unverified. Their conclusions have narrower scope than [C054](../research/claims/C054.md).

### Restoring a fixed argument in a proof

In issue 74 take Γ ⊢R b:E and I_E = λx:E.x. Can one contract a designated I_E b in a sorted subject over Γ even under further binders? A first proposal requires every typable reduct c of b to retain b's assignment E. Then the residual I_L c for E ↠ L can be matched by c:L. Strengthen out any newer binders before using the assumption. Normal b suffices. Another suggested example is b = p T₀ with p:★ → E and the [non-normalizing T₀](../research/claims/C018.md). A surviving rigid application can always use the constant result E once the domain is matched.

The earlier condition becomes restrictive in the five-node test. Set a = g ★ and b = (λf:★ → E.f ★) g with g:W, W →β (★ → J) and E →β J. Reducing the expected input type suffices for b:E. We have b →β a and a:J. Three corners I_E b, b and I_E a all have R assignment E. The only common reduct of b and I_E a is a. It is normal, and the unreduced heads require distinct last arguments g and g ★. Every assignment of a lies below J. Thus an earlier sort-preserving stage matching the residual at a would already have to produce a sorted reduct of J. For a concrete control use the P⁺ and P below as E and J and W = ★ → J. The two types are sorted but a has only assignment J. This challenges early matching in [C010](../research/claims/C010.md).

The later proposal allows the intermediate assignment I_L c to be related **back to b** for E ↠ L and b ↠ c. Add identity and congruence. Terms so related are convertible. If the residual survives a reduction, keep b. If it contracts, choose the same reduct on the b side. Every assignment of I_L c is below L and can be given to b using b:E. For application join the domain and argument assignments, preserving the codomain. For abstraction replay the product premise once for the changed domain, then again for the codomain produced by body induction. The proof needs stability under lifted substitution and projection across reduction for all intervening contexts. It keeps E,b fixed in Γ. Do not require this intermediate relation to be forward reduction.

### Four abstractions

The stronger square from issue 74 tests a change in the **subject** as well. Use the fixed closed types

    P⁺ = Πz:★.Πy:z.Πk:((★ → z) → ★). k (λd:★.I_z y) → ★
    P  = Πz:★.Πy:z.Πk:((★ → z) → ★). k (λd:★.y) → ★.

They have sort ★. Abstract over z,y,k and the last argument and return ★ to inhabit each. Take fresh k:(★ → E) → ★ and put

    M⁺(t) = λf:P⁺.f E t k                 M(t) = λf:P.f E t k.

The substitutions t = b,a and the two annotations form a square of single contractions. M⁺(b) and M(b) use b:E. In M⁺(a), reduce the domain accepting a to J and use I_E a:E in the result. At M(a) the proposed forced assignment for the **body** is N = k (λd:★.a) → ★. The normal declaration of f leaves no further choice once it has received t. A reduct can change the first argument E but it drops out of N. Inverting formation would give a typing of λd:★.g ★. Factoring W and dropping unused declarations would then yield a sorted reduct of J. Conversely such a reduct lets the body of this last lambda abstract at the reduced sort, and k can accept it by changing its assigned domain. A general implication from the three corners to the fourth would address Q014 via the earlier encoding. Restoring b in the requested subject would expand it. Check the asserted uniqueness for **every** reduct and the extraction under the actual prefix. There is no supplied failing instance.

### Retaining the formal argument

Issue 75 first proposed extending the T(f) = f ★ ★ case to Πf:Y.K[T(f)], with Y = ΠX:★.X → X and K[Z] ↠ Πw:Z.B Z w for fresh Z and B:ΠX:★.X → ★. Track surviving copies separately, recover their R sortings from the old assignment and remove intervening binders before joining domains. An expansion can first create the occurrence after contraction, as in (λr:★.f r ★) ★. The proposed proof must project through such creation. The reported 3,024 bounded cases do not prove this.

In the later proposal put T(f,y) = f ★ y. For d = λX:★.λv:X.v we have T(d,y) ↠ y. Replacing y by ★ → ★ admits a lambda at the next input. This refutes reuse of the previous nonproduct argument. Instead retain three subjects and their assignments. O has an old R proof, G has an ordinary proof under fresh X:★,v:X, and N is reconstructed by R. For an ordinary typed map σ from the old local context into the new one, allow the following extra triples in addition to corresponding variables and constructor descent.

| Old | Formal | New | Condition |
|---|---|---|---|
| L | ★ or X | ★ | Lσ ↠ ★ |
| L | v | W | Lσ ≡ W and W:★ by R |

For the last row, from L:M ordinary transport and uniqueness at a common subject reduct give Mσ ≡ ★. Thus Mσ ↠ ★ and the assignment triple is (M,X,★). Ordinary generation forbids v:X or X:★ in function position and forbids v as a sorted assignment. These exclusions are used in application inversion and projection. Different occurrences may take different W. To lift this to Πy:★.Πf:Y.Πw:T(f,y).B T(f,y) w, retain the generic assignments Y, X → X and X while specializing. For each surviving earlier argument recover its own R typing by inversion and thinning. In the open reduction ending at B D z track the terminal occurrence of z. A marked variable applied to an argument cannot become an isolated z by reducing that application. Check that the chosen occurrence really survives the **specialized** path, including contractions that erase or duplicate other copies. The argument breaks when the generic parameter itself has product type, for example v:X → X.

The three-binder example can violate [Q041](../research/questions/Q041.md) already at the first argument c (λz:★.z), c:(★ → ★) → ★. The remaining product can have no lambda-free reduct. A proposed positive control uses fixed f:Y,h:★ → ★ and Πy:★.h ((λr:★.f ★ r) y). The initial product has a lambda-free reduct, and after one input its rigid head precludes another product. The investigator reports 105 combinations, 10,623 reducts, 73,206 edges, 525 dependent cases and 25 with a lambda input. These counts have no independent replay here.

### Comparison with the releases

[Issue 82](../research/claims/C058.md) proves the exact two-declaration descent for g c under its particular declaration and checker. Its dependent result requires plans for D,w,Y. Neither result licenses arbitrary restoration of an argument inside a requested subject, or the projection of a changed formal function occurrence. [Issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83) asks for a q-sorted reduct of the newest declaration in its **actual** prefix of Θ. Success for earlier declarations alone gives no such transport. Even the exact descent must preserve that prefix. The [issue 76 fork](../research/claims/C057.md) now has a pointwise proof including the fresh sorts, with the [second-input restriction removed](../research/claims/C059.md). The controls on minimum numbers of contractions remain proposals.
