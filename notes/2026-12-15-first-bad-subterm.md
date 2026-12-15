# Can an application first create a persistent subterm?

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7720847534) · [Historical EP](../research/problem.md)

**Partial result.** One R-sorted seed attains arbitrarily deep two-branch displays on successive reducts with [no successful infinite test on any reduct](#second-test-a-finite-display-at-each-depth-does-not-suffice). The infinite test is equivalent to [creation of a persistent subterm by one application](#fourth-test-how-much-safety-can-the-two-operands-have). Both operands can be closed and normal with ordinary typings. The stronger version with R typings in the same construction uses a sorted-reduct hypothesis. Historical EP remains open.

## Plan before investigation

Let P be the [two-branch test](2026-12-15-use-both-annotations.md#fourth-test-pull-a-whole-infinite-tree-back-through-a-substitution). Its success survives reduction. Close the obstruction under conversion and look for it at the ends of paths through product fields in ordinary assignments. Look also at **all subterms of all reducts** of a source expression. Try to exclude a first application producing such a subterm by passing to its two operands and their assignments. Check whether the same step could apply to permanent loss of reduction-only sorting. Compare [product depth](2026-12-14-product-depth.md), [C018](../research/claims/C018.md), [C038](../research/claims/C038.md), [paired binders](2026-12-14-head-test-limit.md) and the [actual application obstruction](2026-12-15-delivery-of-identities.md). Stop within eight unsuccessful tests.

## First test. What the assigned types must contain

Use terms with annotated binders up to bound names. Write ↠ for finite compatible reduction including zero steps, ⇝ for deterministic weak-head evaluation to the first head constructor or variable, and ≡ for conversion. Ordinary typing is D and reduction-only typing R. Put I(Y) = λz:Y.z. Recall P(T) requires a finite head computation to a product with codomain

    Πk:Z.k (λh:X.h a)      or      Πk:Z.k (λh:X.(I(Y) h) a)

and continuation at X in the first case and at both X and Y in the second, at every finite depth. All occurrences keep their scopes. P persists under reduction by [head factorization and the two branches](2026-12-15-opening-a-head-proof.md). Substitution preserves P without a typing assumption.

Use three conditions on ordinary terms, all meaningful on raw syntax.

* H(T) means T has a reduct with P. Equivalently T converts to a term with P, by confluence and persistence.
* J(T) means some finite path from T, possibly empty, ends at a term satisfying H. A step exposes a product by reduction then enters its domain or codomain, without supplying the binder.
* S(T) means **no subterm of any reduct** of T satisfies P, counting the whole term as a subterm. Equivalently all those subterms avoid H, or all avoid J, since the extra reductions and projections can be made inside the term.

H and J are conversion invariant and persist under arbitrary substitutions. For J, induct on the length of the path. Join a first exposure from one side with the other term. The product survives and its fields are reducts of the original fields. Lift substitution under any binders. The condition S persists under reduction, subterms and weakening. We do not assume it persists backwards under reduction.

**Two paths at a product.** Let T with P be ordinarily typed and write its first product as Πu:A.C. Write X = Πv:D.E up to head reduction, in the context with u and k. Use the letters d,c to denote choice of domain and codomain at an exposed product. Then the path

    c d d d

from T reaches a term satisfying H, and so does

    c d d c d d d .

These are paths consisting solely of product projections. The endpoint in the first path agrees with X up to conversion and weakening.

Indeed C = Πk:Z.k L, where L is the displayed lambda. Generation of the call of k gives

    Z ≡ Πf:(Πh:X.R).Q                  R ≡ E[a/v] .

The latter equality is read under h. In the direct case invert the application h a and use the declaration of h. For the wrapper the body contracts to h a at the same ordinary type. Product injectivity gives the assertion at either introduction. All comparisons are up to weakening to the common scope. Choose the product and field exposures by confluence. Thus the first endpoint converts to X, which satisfies P. The path c d d c reaches a term convertible to E[a/v]. The first product of X is itself a successful display. Its codomain E has a path d d d to an H term by the very first calculation for X. Substitute the argument for v, keeping the intervening binders. This gives the second path. None of these paths requires evaluating the body of k at a supplied test variable.

In particular for an ordinarily typed product,

    J(Πx:A.B)   iff   J(A) or J(B).

The empty path case is the content here. At H choose a reduct satisfying P. Subject reduction permits the first calculation at that product, giving a nonempty path to H. Pull back along the reductions of the corresponding field by conversion invariance. A nonempty path in the original definition already admits this pullback. The reverse direction uses projection. A literal sort cannot have J.

The two words are incomparable by prefix. From H in ordinary typing one can therefore realize arbitrarily deep finite binary trees of H occurrences in one reduct, at the addresses given by concatenating the two words. At a node first reduce to P, then expose both paths, sharing their common product prefix. The exposures can be joined by confluence and preserve H at the children. Repeat in disjoint positions. All exposed fields are typable by ordinary subject reduction and generation. In particular J forces unbounded product depth even after every reduction. Unlike the [earlier product-depth condition](2026-12-14-product-depth.md), the two paths use specified sequences of **both** kinds of field.

## Second test. A finite display at each depth does not suffice

Adapt the [delayed loop](2026-12-14-head-provenance.md#falsification-by-a-typed-delayed-computation) so that each node can have both children, with the same right and left edges as in the first test. In ★ use the [C018 computations](../research/claims/C018.md#a-loop-with-a-visible-identity) with

    X(t) = ★ → t
    G = λt:★. Πk:(((X(t) → t) → ★)). k (λh:X(t).(I(X(t)) h) ★).

Under t:★, the identity gives I(X(t)) h type X(t), so application to ★ has type t. This gives the lambda type X(t) → t, the displayed product sort ★ and G:★ → ★ by R. With the unnormalized stages Tᵢ of C018, write

    Vᵢ = ★ → Tᵢ         Dᵢ = Vᵢ → Tᵢ         Zᵢ = Dᵢ → ★.

Exact substitution in the open seed gives T₀:★ in R. The two head computations of C018 followed by the G step give

    Tᵢ ⇝ Πk:Zᵢ₊₁.k (λh:Vᵢ₊₁.(I(Vᵢ₊₁) h) ★).

In particular V₀ is a closed R-sorted product. From it every concatenation of the two words of the first test is possible as a path, up to reduction and harmless weakening. One word goes to Vᵢ₊₁, the other to Vᵢ₊₂ from Vᵢ. For each n there is even a reduct of V₀ passing the actual display through n whole levels with both children at every node. Reduce the codomain to the displayed product, then iterate on the two written copies of Vᵢ₊₁ separately. Leave the identity wrappers intact. The reductions for successive depths can be taken as extensions of each other.

Yet **J(V₀) fails**. The product projections can only reach reducts of Vᵢ, Tᵢ, Zᵢ, Dᵢ, the literal sort, or variable-headed k applications. This follows from the displayed equations and [head factorization](../research/claims/C038.md#1-the-descent-test), with open binders weakened as necessary. Only Vᵢ and Dᵢ have any chance of H. In particular the codomain of any exposed product of Tᵢ has variable head, and that of Zᵢ is a sort. If a reduct of some Vᵢ or Dᵢ has P, take a smallest such reduct over all indices. It is a product. Its codomain is a product reduct of Tᵢ and hence a reduct of the computed display. Whether or not the wrapper survives, the X child is a reduct of Vᵢ₊₁ with P, strictly smaller. Remove unused weakenings. This contradiction proves the assertion.

Thus even nested finite approximations from one typed seed with the two required product paths leave a gap. The negative result is about J. It does not assert S for every piece of code inside the loop.

## Third test. Where S first fails

In an ordinarily typed product, lambda or application, inspect the two immediate children with their own contexts.

* A lambda or product has S exactly when both children do. Every reduction in either constructor is internal, and P of a product would itself give a successful proper subterm in its codomain. Sorts and variables have S.
* An application f a with S on both children fails S if and only if there is a head computation f ⇝ λx:A.b with failure of S at b[a/x].

For the latter, take a reduction witnessing failure by a subterm with P. If this subterm is the whole result of the reduction, continue it at the head until a literal product appears. This preserves P. The application at the root has to contract at some stage, since without contraction neither child can produce such a subterm. At the first contraction the function has reduced to a lambda and the argument to some a′. The lambda is a reduct of the first head lambda of f, by the same head factorization as for products (the endpoint lambda has no head step). Thus b[a/x] reduces to this contractum, and the given witness continues from it. Conversely f a itself reaches b[a/x].

If S fails at an ordinarily typed input, choose a smallest subterm failing S. It is an application of two S terms. Its head lambda has S, so A and the open b have S too. We have reached a **single ordinary substitution** destroying S. The argument must itself reduce to a lambda. Otherwise every reduction of b[a/x] lifts to an open reduction with separate reductions of the various copies of a. In detail mark the inserted copies. A step within an image keeps it a reduct of a. A step above images has its applied lambda in the open term since no image can give a lambda. Lift this step, duplicating or dropping the marks by substitution. Induct on the finite sequence.

Continue to a literal product with P at the chosen position, using compatible head steps there. A product inside an image contradicts S of a. Otherwise the product was in the reduced open expression. Its differently reduced copies of a can be joined to a single reduct of a. By persistence this new product still has P. Its open version is ordinarily typed by generation and subject reduction. By [reflection](2026-12-15-use-both-annotations.md#fourth-test-pull-a-whole-infinite-tree-back-through-a-substitution), the open product already had P or the common image has a proper subterm with P. Both contradict S. This proves the assertion also when the argument has no normal form.

## Fourth test. How much safety can the two operands have?

The first two existence questions are equivalent. Each of the last two implies the first two. **All four are equivalent under ClosedSpecializes in ★**, the closed sorted-reduct condition of [C103](../research/claims/C103.md). The missing hypothesis in an earlier draft and the unconditional alternative are detailed below.

1. An ordinarily typed input in some specification satisfies P.
2. An ordinary application of two S terms fails S.
3. In ★ there are two **closed normal** terms f and d, with a direct R typing of f d at ★, such that H(f d). One can prescribe d = λX:★.λz:X.z, its domain H₀ = ΠX:★.X→X, and the assignment H₀ → ★ for f. The parameter of f occurs just once at the head of its body.
4. The same assertion with d the **unary** identity I(H₀), domain H₀ → H₀, and corresponding assignment (H₀ → H₀) → ★ for f.

The third test gives 1 ⇒ 2. Conversely enter the witnessing reduct by ordinary subject reduction and take the subterm by generation. Conditions 3 and 4 each give 2 since normal terms have S, by strict subterm descent at any hypothetical success. Here are the precise uses of earlier results for the remaining implications.

Given 1, erase all sorts to ★, preserving the ordinary typing and P. Close the ambient context by [C052's inhabitant](../formal/FrontierResearch/BlockedCalls/LossChain/Closed.lean) of ΠT:★.T applied to the successive specialized declarations. Use ordinary typed substitution for these choices. P persists, so we have a closed ordinary sorting of a successful W at ★. Alternatively take W to be its first product by ordinary subject reduction.

Use the [ordinary representation argument of C088](../research/claims/C088.md) in ★, with empty local suffix. This is the argument for **ordinary** judgments, including the cast in Section 2 and the enriched proof induction in Section 3. As pointed out in independent review, this uses **ClosedSpecializes** in Section 2 to type each new closed normal argument. See [castClosed](../formal/FrontierResearch/NormalTelescopeCast.lean#L16-L27). Under this hypothesis it gives a normal telescope Z, normal E with Z ⊢R E:★ and closed normal arguments q in declaration order with R assignments convertible to the specialized domains, such that E(q) ↠ W. Put

    B = λZ.E             L = ΠZ.★ .

Both are closed normal terms. We have B:L and L:★ in R. In 3 take

    f = λp:H₀. p L B q .

In 4, writing i = λX:★.λz:X.z, take

    f = λp:H₀→H₀. p i L B q .

All applications have a variable head on the displayed spine. The variable p occurs only there. In both cases the prefix before q has assignment L. For each next argument join its R assignment with the required domain and reduce only the domain in the assigned product, keeping the codomain unchanged. The final assignment is ★ and the introduction product has sort ★. No product sorting after supplying q is needed. This gives all claimed R judgments with exact domains at f d. In both cases f d ↠ B q ↠ E(q) ↠ W. There is no bound on Z. The telescope and the q list cannot both be empty for a witness since E alone is normal in that case.

The direction from 3 to 4 needs no hypothesis. In a witness of 3 the normal body has a single variable head p. Its R typing at ★ under p:H₀ follows by inversion of the lambda typing and reduction of the body assignment. The written domain is itself normal and reduces to H₀. Replace p by p′ i in the context p′:H₀→H₀ by exact R substitution. The result is still normal since p′ i is neutral. The new call with I(H₀) reduces to the original body with i supplied, which has H by conversion. This proof alone gives no reverse change since replacing p′ by a lambda can create redexes. The very first redex can be a nonduplicating one with a fixed normal argument. The conclusion uses H at the call. It does not require P at the first product of the call.

**Unconditional alternative.** If 1 holds, either both fixed calls can be made to satisfy H, or ClosedSpecializes fails in ★. In the latter case use its failed closed telescope directly as Z,E,q in the same two constructions. Then f d reduces to the lost E(q). This is permanent loss after reduction in both call formats. There need not be any display in this second argument. The distinction is substantive. A normal argument q_c = λF:C.F q in the [C088 cast](../research/claims/C088.md#2-a-change-of-type-in-normal-syntax) needs a sortable assignment for F q, not just an ordinary sorting for X(q) after instantiating the previous arguments.

## Fifth test. Retaining the head obstruction unconditionally

The fixed **ordinary** calls do work without the extra hypothesis. Change R to D at the two closed calls and their operands in 3 and 4. Then all four existence questions are equivalent. Use the normal representation of C088 with just this change to its induction invariant. Keep R in the generic normal telescope and generic representatives. Require its normal actuals qᵢ only to have ordinary assignments at the specialized domains.

In the cast step, before the local suffix, X and Y are normal R-sorted open terms in Z. The step applies when X(q) ≡ Y(q), and C = ΠZ.X. The generic declaration c:C → Y is R-valid as before. In the empty context C and X(q) have ordinary sorts by the original product typing and ordinary substitution of the earlier actuals. In ★ the required rule is present. Thus λF:C.F q has D type C → X(q), by successive exact ordinary applications, and by ordinary conversion also C → Y(q). This normal term supplies c. The generic cast using c does not mention q in its written subject or assignments. Its neutral R typing and its reduction after actual substitution are unchanged. At the other steps the generic inductions of C088 use only those generic R judgments, the specialized reductions and conversions, and ordinary legality of the specialized declarations. Hence we get the same E(q) ↠ W with ordinary actuals. The two final normal spines then type in D. This repair was suggested by independent review. It supplies no R assignment for the cast actual.

## Sixth test. Which obstruction implies permanent loss?

Say that a term is lost in a context when no reduct has any R sort there. It need not have an ordinary sort for this definition. If J(T) holds then T has a lost reduct, **in every context**. Follow the permitted product projections and reduce the H endpoint to a P term and then to its first product. Perform the reductions in place so all the product ancestors are present at once. By the [head test](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation), that product has no R sorting in any context. All its reducts are products still satisfying P. The surrounding products persist too, so inverting any proposed R sorting of any reduct of the assembled expression would give a forbidden sorting. This proves the assertion, with the same argument under substitutions.

Consequently at an actual identity supply (λv:L.b) I(Y) with P(Y), **both operands fail S** in their own right, assuming ordinary typing of the application. The argument contains Y. The domain L of the function is convertible to Πz:Y.Y by ordinary generation and product injectivity. Thus each of L's first two fields carries H up to conversion and L has J. In particular L already has a lost reduct. The same reasoning applies at the displayed k use, where Z has J by the first test. If an application of two S terms produces a persistent subterm, the supply with these simultaneous failures cannot itself be its first root contraction with those operands. New failures must intervene.

By contrast failure of S on its own may occur in discarded code. For a conditional example, take a closed ordinary W:★ with P in ★. Then (λz:★.★) W fails S, but it reduces to ★ and every reduct can still be sorted after further reduction by confluence. Moreover J is only a sufficient obstruction to cofinal sorting. The [paired-binder translation](2026-12-14-head-test-limit.md) would take a general failure to one with no such obstruction in any subterm. Nothing here makes J necessary for historical failure.

## Outcome

Independent review checked the product paths, control and application factorization. It caught the use of ClosedSpecializes at the representation step, hence the explicit alternatives above. These are informal results. There is no demonstration of a successful infinite tree, and no resolution of historical EP. The reversed printed rule is a separate negative result.

The application test with S cannot avoid the issue of closing two arguments together. Even requiring normality of both terms and a single call at a fixed normal argument leaves the original head question in its ordinary version. The next test is whether the two operands can be required to pass the mutually defined argument tests of C033 as well. This asks about their behavior on lists, beyond absence of a particular display in the syntax.
