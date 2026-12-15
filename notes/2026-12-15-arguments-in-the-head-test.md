# Arguments in the two-branch head test

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7730502885) · [Problem](../research/problem.md)

**Historical expansion postponement (EP) and the general head test remain open.** Two consecutive displays [force the predicate to return a sort before receiving its argument](#third-test-two-consecutive-displays-force-a-constant-return). More generally, [a recursive condition](#sixth-test-every-arity-and-a-recursive-exclusion-for-later-arguments) rules out entire dependent telescopes as sources of newly exposed products. Applied to the original syntax it excludes witnesses unless [two chains of applications](#a-condition-on-the-supplied-syntax-without-changing-its-representation) escape this condition. Yet [a fixed call](#eighth-test-historical-ep-still-has-to-handle-a-call-between-two-functions-that-cannot-expose-products-or-sorts) with **both operands** unable to expose products or sorts still tests historical EP. These are informal proofs with focused Lean experiments below.

## Plan before investigation

In the [alternating argument tests of C033](../research/claims/C033.md) replace the global R requirement by the actual [two-branch head test](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation). A failure must survive supplying both annotations of each new identity. Try first to make the endpoint close under introduction and neutral application. Then determine which arguments could actually change a verdict. Check the [identity loop](2026-12-15-identity-self-loop.md), the [product-depth control](2026-12-14-product-depth.md), the [delayed terms](2026-12-15-delayed-codomain-comparisons.md) and [paired binders](2026-12-14-head-test-limit.md). The aim is to prove finite escape for every ordinary typing or exhibit a counterexample. After eight unsuccessful tests pivot back to the larger transport problem.

## First test. Four head observations

Use ordinary typing D in ★ with ★:★. An ordinarily sorted witness to the two-branch test in any specification gives one here by erasure. The head steps and displays are unchanged except for the names of sorts. Write ⇝ for deterministic weak-head evaluation to the first lambda, product, sort or variable head, never entering a binder or an argument. All typings and all reductions discussed below are of finite expressions. Divergence refers just to this head computation.

Write P for success on all finite paths of the test. A term with P must reach a product with codomain C of the following literal shape, up to bound names.

    C = Πk:Z.k d
    d = λh:X.h a              with P(X)
    or  λh:X.(I(Y) h) a       with P(X), P(Y)        I(Y) = λz:Y.z

The domains, annotations and operands can use all variables in scope. In particular d **can depend on k**, Y on h and the operand on all binders. P is preserved by raw substitution and reduction as in the [original test](2026-12-14-head-provenance.md). Write P* for having a reduct with P, equivalently being convertible to something with P by confluence.

For a head test at a term m consider forbidding four outcomes of evaluation.

1. A product witnessing P.
2. A literal C as above.
3. A lambda of the displayed form d.
4. I(Y) with P(Y).

The last three mean the indicated shapes at the head itself, without first entering any further binder. In the last two one may more simply forbid **every** lambda with P on its annotation. Under a typed simultaneous substitution, a product already exposed at the head can acquire a successful tree only if it originally had one or an image supplied 2, 3 or 4 literally, by [reflection](2026-12-15-use-both-annotations.md#fourth-test-pull-a-whole-infinite-tree-back-through-a-substitution). This is why merely testing for 1 at the head loses information.

A neutral application admitting no lambda on the left cannot give a forbidden head. For a lambda literal the annotation test is enough. For a product literal the endpoint condition on the body excludes 1 but to exclude 2 one needs control of the **argument** of k in k d. At an actual product constructor under an ordinary substitution, k is a new variable, so the application with k at its head must already be present if the resulting body is literally k d. The subderivation for d can be used. It would not be legitimate to conclude this from a test on the whole body alone.

Before setting up the classes, we determine the possible argument types in a successful display. This gives a restriction **without** any hypotheses about the classes.

## Second test. An inhabitant of a predicate application cannot compute freely

**Lemma.** Suppose C = Πk:Z.k d has a closed ordinary sorting. Here d is arbitrary in the scope of k. If f:C is closed, then for every closed ordinary v:Z the head evaluation of f v diverges. This includes C having no connection with P. There is no normalization premise on any part.

### What if the result type of Z is dependent?

By generation, product exposure and ordinary subject reduction there is a sorted product

    Z ⇝ Πt:D.G           k:Z ⊢D d:D           G[d/t] ≡ ★ .

For the last two statements join the product used for k in the typing of k d with the first product, project the components, and use ordinary conversion and substitution. The displayed D has no k. The result G is read under t:D. Call this return constant if G ≡ ★ **there**.

Fix any closed v:Z. Put d₀ = d[v/k]. At t:D the term v t has ordinary assignment G. Give t the closed value d₀. This has its original required type D. If v d₀ reaches a sort or product, [exact head replay](2026-12-15-equality-at-a-head-display.md#third-test-keep-the-original-assignment-during-the-actual-head-computation) gives a sort or product having the assignment G **before** giving t its value. Indeed expose the preimage head once if the preimage is a variable. Generation makes G convertible to ★. Thus in the nonconstant case v d₀ has no sort or product reduct, by head factorization.

But f v has ordinary assignment v d₀. A lambda reduct would require a product reduct of v d₀ by generation and confluence. A product or sort reduct would require conversion of v d₀ to ★. No variable head can terminate a closed well-typed computation. This proves the claim in the nonconstant case.

### The constant return

In this case evaluate f k with a fresh variable k:Z. Its ordinary assignment k d is neutral. Thus no constructor can be reached. The only possible variable at the head is k. But k with zero operands has a product type up to conversion, with one operand has type ★ up to conversion, and further operands are impossible. None gives the type k d. Hence f k diverges. Substitution gives divergence for **every raw** v in this case.

The boundary matters. For D = ★ take Z = Πt:★.t and d = ★. We have G[d/t] = ★, yet G is the variable t. The nonconstant case is needed even for this normal closed C. A closed inhabitant of every ordinary closed type is available in ★ using the [closed polymorphic inhabitant](../formal/FrontierResearch/BlockedCalls/LossChain/Closed.lean#L12-L23). Thus the distinction is not vacuous.

## Third test. Two consecutive displays force a constant return

Now consider an ordinary display Πr:A.Πk:Z.k d, possibly in any ordinary context in ★. Require just its indicated direct or wrapped shape and that **X reaches a product whose codomain is Πj:Z′.j d′**. The d′ can be arbitrary in its scope. No requirement is needed on later levels or on evaluation of Y. Then

    Z ⇝ Πt:D.G       with G ≡ ★ before supplying d .

Use the same exposure and generation as in the lemma, now with the outer context and r fixed. If G is not convertible to ★, then since G[d/t] reaches ★ the head computation of G must stop at t applied to a list of arguments. Divergence would persist and any other final head would already be ★ or could not become ★. Close every earlier variable including k using ordinary substitution in order and the polymorphic inhabitant. The generic head is still t, as the test never substitutes for t until d is supplied.

In this closed instance d applied to that list reaches ★. It must receive a first ordinary argument b:X, by subject reduction on the open G followed by substitution, ordinary generation of the application and of d's lambda type. The computation therefore requires

    b a[b/h]     followed by the remaining operands

to reach ★. In the wrapped case contract the identity at the head as well. Here all variables of d except h have already been supplied, even in the annotations. The term b a[b/h] has type the closed instance of Πj:Z′.j d′ obtained by supplying a[b/h] to the exposed product of X. This follows by ordinary application, product injectivity and conversion of the argument to the sorted exposed domain. It cannot itself reach ★ since it has product type. With any next operand its head computation diverges by test two. That operand has the required ordinary type by inversion of the whole typed spine. Extra operands preserve the divergence. This proves the assertion.

The same result on the outer return holds in the original specification. After erasing sorts the head path of G to ★ lifts to the very same path to some literal sort in the original syntax. This follows step by step since erasure retains every constructor and commutes with substitution. The original G[d/t] converts to the sort assigned to k d by ordinary generation. Two literal sorts cannot convert unless identical. No uniqueness of general PTS assignments is needed.

## Fourth test. An arbitrary telescope before the final predicate

Consider an ordinarily sorted type T convertible to an ordinarily sorted expression of the following form in the current context.

    ΠΔ.Πk:Z.k d                                      (1)

Here Δ is **any** finite telescope, including the empty one. All dependencies are allowed, including k in d. In any specification, if m has ordinary type T, **no ordinarily typed application of m, including m itself, has a product or sort reduct**. Even if the spine starts with another typing of m in a nonfunctional system, erase both typings to ★. They now begin at convertible assignments by uniqueness up to conversion, as pointed out in review.

For the proof erase to ★ and close the whole context, keeping the chosen reductions. With at most |Δ| operands, product injectivity and ordinary substitution give a product assignment up to conversion, incompatible with the proposed result. After exactly |Δ| the assignment is a closed instance of Πk:Z.k d. One more ordinary operand forces divergence by test two, even with more operands pending. This contradicts any product or sort reduct by standardization. In an open scope the computation could instead reach a variable head, so we assert the exclusion of the two constructors there. Independent review suggested this generality.

The same proof applies if the conversion to (1) only becomes available after earlier parameters have received their actual values. In particular test three did not need the literal shape of d. It suffices that the type D of d converts to (1). Indeed the arguments at the t head would turn this d into a sort. For the displayed case D converts to

    Πh:X.C′[a/r′]

in ★, where Πr′:A′.C′ is the first product of X. To see this, contract the identity in the body if needed and use generation at h a, uniqueness up to conversion and ordinary formation. In this equation h may occur in a, and X, C′, a may use the older k. The equation is in that longer context, the D on the left being weakened there. One may close k first to exhibit the same form over the earlier context in ★. Thus the literal direct call and the identity call both force the restriction.

### Pulling an observation back to the source

For example, in ★ let σ supply some variables by ordinary actuals whose **assigned types in the target** all have form (1) up to conversion. The other variables may be renamed. For any ordinarily typed expression m, if mσ reaches a product or sort, m already does so, in the same number of head steps, with the very same result after substitution. Indeed the only other possibility is a terminating open head with one of the replaced variables and its arguments. Ordinary substitution gives a typed instance of this spine contrary to the fourth test. This uses no condition on the number of operands or on their types.

In particular neither an unready identity annotation nor an unready receiver annotation in the [synchronized obstruction](2026-12-15-delivery-of-identities.md#consequence-for-the-infinite-tree) can acquire its required product from a variable of this class. A direct occurrence where a whole image is tested as a **lambda** is different. For P itself we also have reflection if no image is literally a lambda whose annotation has P. In that case no interfering argument or identity is supplied, and an entire C image is excluded by the fourth test. Apply the reflection in test one after pulling back the first product. The hypothesis about lambdas matters because the fourth test allows lambda reducts.

## Fifth test. An endpoint that tests only types

We now avoid a difficulty of the first endpoint. Checking a lambda directly for a bad domain would still allow the application of a term of type (1) to fail the test by returning a lambda. Instead propagate the obligation through the **type written for k**.

For any raw expression m in ★ call a path the following finite test. Begin with m and make zero or more choices. At each choice expose a product by any reduction and continue with either component, leaving every binder variable fresh. At the end test P*. Write H(m) if **no** path succeeds. The star in P* is important, since we compare convertible assignments.

H is invariant under conversion. Indeed take a path to P* and at the first product join with the other expression, obtaining a product below both. Continue by induction on path length in the corresponding component, since the projected component is convertible to the original one. At length zero use confluence. H is preserved and reflected by injective renamings, including weakening. For reflection of a successful path in the renamed term lift the finite reductions along the renaming, since no new redex is created, and lift all finite P tests in the same way. The distinguished fresh binders of the pattern are never identified with the older variables.

**Formation lemma.** For an ordinarily sorted product in ★,

    H(Πx:A.B)    iff    H(A) and H(B) .

Left to right follows by choosing one component. For right to left a nonempty path projects through reductions of its components. A length-zero failure would give a product reduct with P. In that reduct the codomain is C as in test one. Follow these three product choices from the reduct,

    codomain C,     domain Z of C,     domain D of the first product of Z .

By generation, D converts to a product with domain X in the extension by k. Hence D has a product reduct whose domain satisfies P*. In detail, join the weakened D to the product assigned at the lambda. Since the common reduct is a product and X has P, its domain has P too. Remove the weakening on the reduction and on that property. Thus the path from C through Z, D and this last domain contradicts H(B). This part of the argument alone does not need constancy of the return or inactivity of the inhabitants. It is essential that the product assigned to the lambda has the written annotation as its domain up to conversion.

There are other equivalent ways of propagating this failure. For example, already D satisfies P*. In the extension by k, use test four's displayed conversion. The product Πh:X.C′[a/r′] has P by the literal first display of X and stability of the required children under substitution. Since D is convertible to it, it has a reduct with P, and weakening reflects that fact. Thus in a successful display both the argument type D of k and the annotation X of the lambda would satisfy P*, in addition to their respective telescope properties.

### Which arguments can change a verdict?

Use ordinary triples (Γ,m,T) in ★, with Γ ⊢D m:T and Γ ⊢D T:★. An allowed future is any ordinary well-typed weakening and injective renaming, including the identity. Tests may first take any such future. For a class K of triples, let F(K) consist of the triples for which H holds after **every finite well-typed list of K arguments** there, including no arguments. As in [C033](../research/claims/C033.md#2-two-classes-of-arguments), allow product choices up to ordinary conversion and continue at the ordinary instantiated codomain. Tests are at the actual subject, independently of the convertible representative of its assignment. F reverses inclusion. Take L the least fixed point of F squared and U = F(L), so L = F(U) and L ⊆ U. The inclusion follows since U too is a fixed point of F squared. These are classes for H in this note only.

Both classes persist under futures by composition and under changing an assignment by conversion. A variable is lower (in L) since every test has a variable head. At a sort assignment there are no further operands, so H suffices for lower membership. A lower head applied to an upper (in U) argument stays lower, and an upper head applied to a lower argument stays upper. After each permitted future, prepend that argument to the tested list, using its persistence. An applied lambda and its immediate contractum agree in membership at a common type by head reduction and conversion invariance of H, also with more arguments.

**A type of form (1) admits only lower members.** More precisely, every ordinary triple at such a type belongs to L. Indeed no tested application can reach a product even with arbitrary ordinary arguments, by test four. Every nonempty path and every instance of P* requires a product reduct. This shows exactly why it is useful to have an endpoint testing only types.

Consequently in a successful display, **all** ordinary subjects with assignment X, D, or the inferred result type of h a are lower. The assertion about h a refers to the direct call in the scope of h, after any identity contraction. The first two types have at least one binder before the last predicate, and the third is already the predicate product up to conversion. Moreover U and L agree at the declaration Z of k. Indeed Z converts to D → ★ by test three. Every possible first ordinary operand at D is lower, and the result at ★ takes no further operands. Thus any upper subject passes all upper tests there. This includes all arities of the earlier context and all terms inside Z. In contrast, the **type expression** X as a subject at ★ is outside U since it has P.

## Sixth test. Every arity and a recursive exclusion for later arguments

The case split in test two can be bypassed. It was useful for finding the result about Z, but replay gives the following stronger statement.

    T ≡ ΠΔ.Πk:Z.k d₁ … dₙ                            (2)

permits the full conclusion of test four for **every** n ≥ 0. All dᵢ may mention k. Indeed with all Δ arguments already supplied, keep k fresh. Apply the current function to k with its original typing, obtaining the variable-headed assignment. A constructor at the head after supplying just k has a preimage with that constructor and the *original* assignment by exact head replay. No such preimage is possible. This works in an open context without closing it. It rules out a lambda too at this and all later stages. This proof uses no constant-return assumption on Z.

### More binders after the variable

Here is a finite inductive test for a larger class of telescope types. Work in ★. Each cited telescope or body may be taken up to ordinary conversion in its indicated scope. Expose an ordinarily sorted type as

    T ≡ Πx₁:A₁.…Πxₙ:Aₙ.R        R headed by xⱼ,  1 ≤ j ≤ n .

In each Aᵢ for j < i ≤ n allow any of the following.

* It has a product telescope, possibly empty, ending in ★.
* It has a product telescope ending in a head xₗ with j < l < i, with any operands.
* It satisfies this very inductive test with its **own** telescope and its own selected head.

There are no restrictions on A₁,…,Aⱼ. In particular (2) is the case j = n. A finite proof of the test persists under ordinary substitution from the earlier context, by substitution of the conversions and preservation of the displayed bound heads. To check literal normal telescopes with these rules one recurses just on strict subexpressions. This claim of finiteness does not address finding convertible telescopes of nonnormal terms.

**Conclusion.** For every m:T and every ordinarily typed list, neither a product nor a sort can be reached at the head. With at least n operands a lambda cannot be reached either. Every such m is therefore lower.

**Proof.** Induct on the finite test. Product generation suffices before n operands. To exclude a constructor at n, specialize all the operands before j. Keep xⱼ,…,xₙ as fresh variables at the resulting declarations. Apply the partial function to these variables. It has the indicated neutral assignment R with just that prefix supplied. Use conversion to the indicated telescope and ordinary application throughout. The remaining actuals use none of these fresh variables. Suppose their substitution permits head evaluation to a constructor.

In the open computation perform β steps and allow replacing a focused xⱼ alone by its actual, even under any number of pending arguments. This is permitted by the original assignment of that actual after supplying its predecessors. The open assignment of the entire application remains fixed as in [test three of the replay argument](2026-12-15-equality-at-a-head-display.md#third-test-keep-the-original-assignment-during-the-actual-head-computation). The concrete state is unchanged at this replacement, and each β step consumes one concrete step. There are no consecutive replacements, since the value uses only the earlier context. This simulation needs no original typings of the later actuals before the substitution.

An open constructor is impossible at that neutral assignment. A head in the earlier context would block the observation. If a later xᵢ with r arguments reaches the head, inspect the telescope at its declaration. In the first two alternatives no partial application can have the required assignment headed by xⱼ. Before all its inputs there is still a product, at the end there is a sort or a distinct variable head, and further application is impossible. In the third alternative at least as many arguments as its own telescope length are necessary, by product generation again. After actual substitution we then have a typed application of the supplied value at an instance of that smaller test. By induction it cannot expose any constructor. This contradicts the remaining concrete steps. These cases exhaust the possibilities over a finite path. Additional operands beyond n would require a lambda at n. This completes the proof.

### Examples and sharp edges

* The result allows arbitrary earlier inputs, including function arguments at impredicative types. For instance ΠX:★.Πu:(X → ★).Πv:(ΠY:★.Y).X passes. In the second alternative the intervening head must be well typed. For example ΠX:★.ΠY:★.Πz:Y.X passes by that alternative even though supplying the same term for X and Y later is allowed.
* Permitting xⱼ itself as the final head of a later declaration fails at ΠX:★.X → X. The ordinary polymorphic identity returns a product after the two actuals ★ and (★ → ★).
* Permitting an arbitrary head **earlier** than j also fails. The first attempted type ΠF:(★ → ★).ΠX:★.Πz:F X.X leaves the conversion from F X to X unjustified in the open scope. Instead put a selector **before** X,

      ΠF:(★ → ★).Πp:(ΠW:★.F W → W).ΠX:★.Πz:F X.X .

  Use the term with those four lambda annotations and body p X z. Supply I(★) for F, the polymorphic identity for p, ★ for X and ★ → ★ for z. The typing of p uses ordinary conversion at the instantiated declaration. The result reaches the product ★ → ★. Here the only later declaration ends at the earlier F. This also explains why the proof had to specialize the prefix before j.

## Seventh test. Locating two conflicting applications in the original syntax

A gap means upper and not lower for the classes of test five. A gap has a nonempty finite list of upper arguments in some future whose application has a product reduct. Indeed it must fail H and the empty case passes in every future. A lambda must be reached before consuming the first operand. Renaming reflects this lambda exposure. In particular, gaps can occur only at types admitting a product.

The following rules give sufficient tests that U and L agree at a type, in all its ordinary substitution instances.

1. Use ★ or the test of section six.
2. Use a product whose domain and open codomain already pass.
3. Use ordinary conversion.

For the product, suppose an upper member faces an upper list in any future. A first operand at its specialized domain must be lower. Thus the first application is upper. The codomain test in the newly specialized scope makes this result lower so it passes the rest. Empty lists already pass. One can also allow indefinite recursion through the **codomain alone** when the domains have already been settled. Induct on the remaining test length. No such argument would settle circular demands on the domain. At each new finite layer one may require only that an exposed product have a settled domain and a return in that same layer under every ordinary substitution. For instance a type continually exposing ★ as the next domain needs no last product. This observation concerns agreement on subjects **at** these types, not the truth of H on the type expressions themselves.

### A condition on the supplied syntax, without changing its representation

Take any ordinary typed m in any context of ★ with H(m) false. This includes erasure of an ordinarily sorted witness to the two-branch test. Then a syntactic application f a occurs somewhere in m such that, after **one and the same ordinary substitution by lower images** in its own context,

* f and a are both gaps,
* stripping any number of final operands from **either** of them in the original syntax still gives a gap under that substitution, all the way to a literal lambda,
* the application of the two is not upper. In some future a further list of lower arguments, possibly empty, gives a failing H test on this application.

Thus every type on **both** prefixes must escape the preceding rules. This includes the actual function applied, the actual argument and all the intermediate applications inside them on the way out from their leading lambdas. The rules can equally be applied at the original open assignments, since they were required to persist under all ordinary substitutions.

For a proof, call a subexpression good here if under every ordinary substitution of lower images into its context it is upper at the substituted assignment. The assignment chosen from ordinary generation makes no difference by uniqueness. The identity map is allowed. In particular m is not good. Choose a smallest subexpression not good in its own context. All the immediate parts are good, in their respective scopes. It cannot be a variable or a sort. A product is good by test five's formation lemma on the specialized fields, extending the substitution with a fresh lower variable to test the codomain. A lambda always passes its own empty test since a lambda cannot reduce to a product. On a nonempty lower list take the first argument into the substitution of its body, using ordinary conversion to the specialized annotation. The body is good, and head contraction relates the original test to this instance. Thus a lambda would be good too.

It remains an application. Choose a lower substitution witnessing nonmembership in U. Both parts are upper there. A lower function would give a lower result, and a lower argument would give an upper result. Hence both parts are gaps. For any gap prefix that is an application, its function must still be a gap since it is upper by minimality and takes an upper argument. The bare head cannot be a variable, since its image was lower, or a product or sort, which cannot take arguments. This proves the assertions.

This test applies at subterms inside annotations too. No conversion of the input to a different application tree is needed. The upper and lower tests on actual terms are not claimed decidable. For example the negative conclusion about a finite pair of normal type expressions can be used by just checking the indicated product trees and the syntactic condition of the sixth test.

### Controls for the product paths

The [unbounded product depth control](2026-12-14-product-depth.md) repeatedly exposes a product with the next term X inside the domain. A limit on path length would discard it. H permits arbitrarily long paths. In that control with frame(X) = Πh:((X → X) → ★).h I(X), no recursive stage is convertible to a P term since the first codomain is neutral. Neither is (X → X) → ★. At X → X the next X unfolds to the same kind of frame, which cannot yield the required lambda body because the identity's variable is unapplied. These and the sort and neutral cases exhaust the finite paths up to conversion.

More importantly in the [delayed example](2026-12-14-head-provenance.md#falsification-by-a-typed-delayed-computation), put Vᵢ = ★ → Tᵢ. The relevant products up to conversion are Vᵢ and

    Tᵢ ≡ Πk:Zᵢ.k (λh:Vᵢ₊₁.h ★)
    Zᵢ = (Vᵢ₊₁ → Tᵢ₊₁) → ★ .

All these pass H. Indeed by the cited descent no Vᵢ has P*. The codomain of the exhibited product for Tᵢ is variable-headed, so Tᵢ has no P*. For Zᵢ use its sort codomain. At its domain Vᵢ₊₁ → Tᵢ₊₁ the only possible P* would already require P* at Vᵢ₊₂ by head factorization on Tᵢ₊₁ and projection of the lambda annotation. Thus no endpoint along the finite paths succeeds. To exhaust the paths, at each product use conversion to its displayed representative. The additional targets are ★ and variable-headed expressions, neither admitting a product. This retains the distinction between literal displays and arbitrary internal computations.

### The loop at a polymorphic identity still matters

If H holds on every ordinary term the two classes coincide and contain every ordinary triple. Conversely, if the two classes coincide the preceding application obstruction proves H for every such term. Also, if H fails somewhere, a P witness occurs in an ordinary typing, by ordinary subject reduction and generation along the chosen path. Thus this agreement question is **exactly** finite escape from the head test. It is separate from the agreement for actual handling in C033.

In ★ put L₀ = ΠA:★.A → A and i = λA:★.λx:A.x. This i is upper. A lower first argument A is accepted, the partial lambda passes the empty H test, and a lower second argument x passes all further tests after the two head steps. In fact i is lower in the empty context exactly if there is no ordinary P witness. To see necessity, suppose there is an upper triple b at B which is not lower, as guaranteed above upon failure. We need B itself lower at ★ in order to test i with B. This need not follow from the hypothesis on b. The following argument avoids that assumption.

Take an ordinarily sorted term W with P in ★ and close it as in test three. Use the [unconditional normal representation](2026-12-15-normal-inputs-for-head-observations.md#third-test-an-unconditional-representation) to obtain a closed normal telescope Z with closed normal actuals q, and a normal E at ★ in Z with E(q) ↠ W. All the actuals are upper at the specialized declarations in the new classes. Indeed the first is i. Every other actual is of form λF:C.F q₁ … qⱼ₋₁ with the earlier upper actuals as operands. Its empty test passes and a lower first argument applied to the upper actuals gives a lower result, so every remaining lower list passes. This uses the ordinary typings and conversions from the representation.

Write

    K = ΠZ.★       A = K → ★        B = λZ.E
    b = λz:K.z q                    g = λp:L₀.p A b B .

The terms K and A are lower at ★ since they are normal. A normal term cannot have P by strict descent, and the same check applies at all product paths in a normal expression. B is upper by the good-expression proof above since no application in its normal syntax has a lambda at its head. The same argument as for the supplied projections gives b upper. Hence g is upper. Indeed its first lower input can take the three upper arguments, and the empty test is just at a lambda. But g i ↠ E(q) ↠ W so H fails. A lower i would contradict g upper. Here the upper g really does have assignment L₀ → ★ with H, independently of the types of the intermediate applications in the representation.

Every lower p at L₀ must therefore fail to return its input in the presence of a witness W. In fact p (L₀ → ★) g i would fail H if it did. The three arguments are upper and a lower p must pass them. Work in p's context with the closed terms weakened. Thus the possibility of a circular dependency has not disappeared. As in the [earlier loop calculation](2026-12-15-identity-self-loop.md#first-test-a-criterion-for-the-edge), i passes even against L enlarged by just the empty-context triple of g. That triple cannot serve as the type argument, and if used as second operand then the entire remainder consists of at most one lower argument at L₀. Adding the empty-context triple of i now defeats this test at i itself.

## Eighth test. Historical EP still has to handle a call between two functions that cannot expose products or sorts

Use Ω⁺ and e for the universal historical problem, or separately ★ with e its sole sort for the one-sort problem. All statements about the H classes continue to refer to the ordinary erasure in ★. In this section the **handling classes** refer to the actual C033 test at the original specification, using D and R and all its permitted changes of context. Recall that handling requires a further R typing at a reduct of the requested assignment after **every** subject reduction. Its classes have the two application laws and invariance under conversion among legal triples, as recalled in the [identity loop note](2026-12-15-identity-self-loop.md#first-test-a-criterion-for-the-edge).

Use only the following fixed closed normal types and operator. The arrow is nondependent.

    L₀ = ΠA:e.A → A            i = λA:e.λx:A.x
    O = ΠX:e.X                 D₀ = e → O
    T = D₀ → O                 Y = L₀ → T
    F = λa:Y.a i .

All these types have R sort e and F has R assignment Y → T by direct introduction and application. In particular **Y → T, Y and T all have form (2)**, ending in the last bound variable with zero operands. So no ordinary inhabitant of any of these three types in any context can expose a sort or product with any typed list of arguments. All are lower in the H test. This applies even to an independent ordinary typing of the list, by erasure and uniqueness. Lambda observations before all inputs have been supplied are still possible.

**Equivalence.** Failure of EP is equivalent to the existence of a closed normal b with R assignment Y such that F b has a reduct with **no R-typable further reduct at any assignment**. One may require F and b both to be upper in the actual handling test. One may also require b to have the following form, for closed normal A, u, B as in the [fourth identity-loop test](2026-12-15-identity-self-loop.md#fourth-test-a-permanent-loss-with-finitely-described-upper-witnesses),

    b = λp:L₀.λr:D₀.r (p A u B) .

Thus F b initially has just its root redex. Both operands and their assigned types are normal. The reduction to a permanent loss may need further steps. No bound on those steps, or on the local contexts inside the prior representation, is assumed.

### Proof

If the call has such a reduct then ordinary subject reduction gives that reduct type T. Even the weaker conclusion of historical EP would give it an R assignment. Conversely assume EP fails. By the fourth test just cited there is a closed normal g = λp:L₀.p A u B of R type L₀ → e, upper for handling, with g i ↠ n where n has no R-typable reduct. This uses precisely the prior permanent-loss version with upper certificates. The older closed arguments and their typings are not reconstructed from their shapes alone.

In p:L₀ the body p A u B has R assignment e by inversion and assignment reduction. Weaken into r:D₀ and apply r. This gives b its displayed R typing with the exact result O. The expression is normal. Now

    F b ↠ b i ↠ λr:D₀.r (i A u B) ↠ λr:D₀.r n .

For the last reduction decompose the reduction from g i into single steps. Since g i itself has an R typing, at least one step is needed. Its first step must consume the outer lambda by normality of g and i. Thus i A u B ↠ n. Every reduct of the last displayed lambda has the identical form with a reduct of n, by normality of D₀ and the variable head. An R typing would give its argument an R assignment by inversion. Remove r by [strengthening](../formal/FrontierResearch/Thin.lean#L116-L131). This contradicts the choice of n.

For the two positive handling tests, i is upper by the identity calculation. F is upper by normal R typing at the empty test and by passing i to a lower first argument in any nonempty test. For b the empty test is again immediate. In any permitted future let p′ be a first lower input. The term v = p′ A u B handles e because g is upper and g p′ reduces to v. The same holds in every further permitted future. Hence v is lower at e, since no ordinary product choice exists at e.

It remains to check λr:D₀.r v at T. For handling alone, any reduct has only reduced v. Respond there at exact e and rebuild the application to r and the introduction at D₀ → O. The assignment O is closed and R-sorted. At a first further lower input r′ use r′ on v, which is in particular upper. The result is lower and passes every remaining list. This proves b upper. Thus under failure both F and b would lie in the gap for **handling**, since their joint application fails the empty handling test. The positive premises require no rule converting a lost sort into an R proof.

### What does this leave?

The fourth and sixth tests exclude a product or literal sort reduct after any typed argument list. The applications can still have a sort as assignment. For example with r:D₀ the application (F b) r e has assignment e and reduces to a neutral term headed by r. In the handling problem the loss can still occur **inside an argument at a neutral head, under a lambda**. This is a separate obstruction from the [paired-binder control](2026-12-14-head-test-limit.md), which rules out requiring a visible display anywhere in every loss. Here the claim concerns the two callable interfaces, with no restriction on the subterms of their inputs or reducts.

There is also a direct connection with [C096](../research/claims/C096.md#where-the-bad-step-would-be). In its construction the type ΠZ.E ends in Πk:Z′.k (λd:e.g e). Its normal identity thus has an assignment of form (2), as do the convertible requested assignments along the route. This observation leaves every dependency of the long local suffix in [C089](../research/claims/C089.md#tests) in place. It does not give a sorting of the specialized return. The unknown comparison needed in an actual R proof concerns that return, even when neither the supplied value nor the function can expose a product or literal sort under application.

## Checks, limits and next question

An independent read-only review checked the two cases in test two, the generalization to telescopes, the endpoint and application arguments, and the fixed conflict against its earlier fourth-test dependency. It suggested closing the entire telescope, allowing independent spine typings by erasure, and the neutral-result qualification at the end.

**Decision.** The new exclusion rules out a sort or product observation in families that can still contain handling gaps. The fixed application in test eight gives the obstruction. Stop the attempt to infer handling from absence of such observations. Can the argument under the neutral r in that application always be repaired after reduction by recovering a sorted assignment, or can its actual assignment be forced to have no such reduct? This is the full open implication. The loop at i for the display classes remains open as well. The [printed orientation](../research/claims/C001.md) is separately refuted.

### Lean test of dependent returns

The following snippets were tested separately with Lean 4.33.1 via `LEAN_NUM_THREADS=1 lake env lean --stdin` from `formal/` on local base `0853b61dbcfb3724ab6f02c36d1d4e38f7a0fd43`. Prepend the [second replay block](2026-12-15-equality-at-a-head-display.md#can-the-simulated-head-run-keep-the-exact-original-assignment) including its import, omitting its print command. The tests use arbitrary specifications. The first asks whether observing an assigned expression as a product or sort forces the original assignment to convert to a sort, including the lambda-reduct use in test two. Both axiom reports listed `propext, Quot.sound`.

```lean
namespace FrontierResearch.HeadReplay
open Tm Regular Uniqueness WeakHead TwinStream
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
    {m f A B T W : Tm S} {σ : Nat → Tm S} {s : S}

theorem beforePi (x : ∀ {j U}, Lookup Γ j U → D P Γ (σ j) U)
    (idem : ∀ j, (σ j).sub σ = σ j) (d : D P Γ m T)
    (h : Head (m.sub σ) (pi A B)) : ∃ t, Conv T (sort t) := by
  obtain ⟨w,r,e⟩ := replay x idem d h
  have g : ∃ L E, D P Γ (pi L E) T := by
    cases w with
    | var i => exact ⟨A,B,e ▸ typed x r⟩
    | pi L E => exact ⟨L,E,r⟩
    | _ => cases e
  obtain ⟨_,_,g⟩ := g
  cases view g with
  | prod _ _ _ c => exact ⟨_,c.symm⟩

theorem beforeSort (x : ∀ {j U}, Lookup Γ j U → D P Γ (σ j) U)
    (idem : ∀ j, (σ j).sub σ = σ j) (d : D P Γ m T)
    (h : Head (m.sub σ) (sort s)) : ∃ t, Conv T (sort t) := by
  obtain ⟨w,r,e⟩ := replay x idem d h
  have g : D P Γ (sort s) T := by
    cases w with
    | var => rw [← e]; exact typed x r
    | sort => cases e; exact r
    | _ => cases e
  cases view g with
  | ax _ c => exact ⟨_,c.symm⟩

theorem byLambda (x : ∀ {j U}, Lookup Γ j U → D P Γ (σ j) U)
    (idem : ∀ j, (σ j).sub σ = σ j) (d : D P Γ m T)
    (g : D P Δ f (m.sub σ)) (h : Red f (lam A B)) :
    ∃ t, Conv T (sort t) := by
  cases view (Subject.reduction g h) with
  | abs _ _ c =>
    obtain ⟨_,p,q⟩ := c.join
    obtain ⟨_,_,rfl,_,_⟩ := p.pi_inv
    obtain ⟨_,_,opened⟩ := HeadFrame.readyOf (standard q)
    exact beforePi x idem d opened

#print axioms beforeSort
#print axioms byLambda
end FrontierResearch.HeadReplay
```

### Lean test of arbitrary arity

Can any constructor be reached after replay at a variable-headed assignment with an arbitrary number of arguments? This is the core of test six. The answer in `noConstructor` is negative under the exact replay hypotheses. The first draft used the local constructor name in place of `Tm.var` in two equalities. After qualification the check passed and the axiom report listed `propext, Quot.sound`. No new axioms or incomplete proofs are used. These checks do not certify the argument classes, recursion on later slots or the historical equivalence.

```lean
namespace FrontierResearch.HeadReplay
open Tm Regular Uniqueness TwinStream
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
    {m n T : Tm S} {σ : Nat → Tm S}

inductive Rigid : Tm S → Prop where
  | var (j : Nat) : Rigid (var j)
  | app {f : Tm S} (r : Rigid f) (a : Tm S) : Rigid (app f a)

theorem Rigid.red (r : Rigid m) (p : Red m n) : Rigid n := by
  induction r generalizing n with
  | var j =>
    have k : n = Tm.var j := by
      refine p.preserve (Q := fun v => v = Tm.var j) ?_ rfl
      intro x y e b
      subst x
      cases b
      rfl
    rw [k]
    exact .var _
  | app _ _ ih =>
    obtain ⟨_,_,h,_,rfl | ⟨_,_,rfl,_⟩⟩ := Root.fromApp p
    · exact .app (ih h) _
    cases ih h

def Ctor : Tm S → Prop
  | pi _ _ | lam _ _ | sort _ => True
  | _ => False

theorem nonCtor (r : Rigid T) (d : D P Γ m T) (c : Ctor m) : False := by
  cases view d with
  | ax _ e =>
    obtain ⟨_,u,v⟩ := e.join
    rw [u.fromSort] at v
    cases r.red v
  | abs _ _ e | prod _ _ _ e =>
    obtain ⟨_,u,v⟩ := e.join
    first
    | obtain ⟨_,_,rfl,_,_⟩ := u.pi_inv
      cases r.red v
    | rw [u.fromSort] at v
      cases r.red v
  | _ => exact c

theorem noConstructor (x : ∀ {j U}, Lookup Γ j U → D P Γ (σ j) U)
    (idem : ∀ j, (σ j).sub σ = σ j) (d : D P Γ m T) (r : Rigid T)
    (h : Head (m.sub σ) n) : ¬ Ctor n := by
  intro c
  obtain ⟨w,g,e⟩ := replay x idem d h
  subst n
  cases w with
  | var j => exact nonCtor r (typed x g) c
  | _ => exact nonCtor r g c

#print axioms noConstructor
end FrontierResearch.HeadReplay
```
