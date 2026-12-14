# What a logical relation for postponement must distinguish

14 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7716918529) · [Rules](../research/problem.md) · [Finite demands](finite-demands-ep.md)

**Informal proof. Historical EP remains open.** The fixed point sought in [C014](../research/claims/C014.md) cannot be obtained just from the local tests used to verify its substitution lemma. A stronger endpoint predicate has the same closure properties there but admits no such fixed point, already in ★:★. The two predicates differ on an explicit closed R judgment. The positive property used to separate them is closure under supplying cofinally many typed stages without a final stage.

## Two endpoint tests

In an R-valid context let H(m,T) mean that after each m ↠ n some n ↠ v admits v:V by R for some T ↠ V. Write P(m) if there is a uniform finite bound on the length of a path starting at m and repeating this move

    reduce to any Πx:A.B, then continue at A.

All reductions include annotations. P is invariant under conversion. For each length d, existence of a path is invariant by induction on d. Join the two starting terms at a reduct of the selected product and use the induction hypothesis on the domain. A variable-to-variable renaming preserves P. For example, factor the question of a first product through deterministic weak head exposure, which commutes with such renaming in both directions, and repeat on the domain. Arbitrary exposures give convertible domains.

Put H′(m,T) = H(m,T) and P(m). Both tests have the following properties.

* Convertibility on either side and persistence under the variable maps of [Spines](../formal/FrontierResearch/Spines.lean). For H, project subject requests by confluence, join assignments, and under renaming use cofinality of iterated complete development, which commutes with renaming.
* A positive answer supplies a genuine finite R reply to every requested subject reduction. At a literal sort the assignment is exact.
* Variable lookups and sort axioms pass in valid contexts. If f cannot reduce to a lambda, appending a handled argument to handled f at a product preserves handling at the instantiated codomain. The application cannot expose a product. Join the assignment domains at each requested pair of component reducts as in Spines.neutralStep.
* In product formation choose a sorted domain reduct and a sorted open codomain reduct under that declaration. As usual this requires the codomain test under the resulting extension. The new domain path bound is one plus the old domain bound. The body has no effect on that bound.
* For an unapplied lambda the bound is zero. Choose a sorted domain reduct. In the extended context first answer the body and then ask the codomain sorting induction for the body’s chosen assignment reduction. This forms the required product and types the lambda reduct in R. With at least one argument, pass to the substituted body by a root contraction and conversion invariance. This last step uses the simultaneous induction for the supplied argument.
* In fact on any ordinary judgment whose assigned type is not convertible to a sort, H and H′ agree. A product reduct of the subject would contradict ordinary subject reduction and product generation.

## No fixed point for H′

Use [C033](../research/claims/C033.md)'s operator with H′ as endpoint. Its inputs are classes K of ordinary triples with sorted type. Test all future variable maps preserving ordinary and R typings into valid contexts, then any finite stack, including empty. At each step choose an ordinarily sorted product convertible to the current type and an ordinary argument at its domain also belonging to K. Continue at the instantiated codomain. At the end test H′ at any convertible type.

Suppose a class K passes these tests on its members and admits every legal triple passing them. As in Spines.fundamental, induct on an R derivation after ordinary simultaneous substitution by images passing the tests. Keep the domain and codomain inductions for any syntactic product subject alongside its conclusion. Variable and weakening use the substitution hypotheses. Axiom and product use the empty stack since a sort cannot convert to a product. At application the argument induction passes all future tests, hence admits that argument into K by ordinary type correctness of the function product and domain generation. Prepend it to the stack. At abstraction the product premise supplies its two inductions, as above. For a nonempty stack the first argument passes because it belongs to K. For the empty stack extend with a fresh variable, which passes by neutral application. Assignment reduction uses conversion invariance. This proves H′ for every R judgment by identity substitution and the empty stack.

But the closed [C018](../research/claims/C018.md) seed has R sort ★ by [Certify.typed](../formal/FrontierResearch/Certify.lean). Its successive stages unfold to

    frame(X) = Πh:((X → X) → ★). h (λz:X.z)

with X the next stage. Three consecutive domain choices lead to X. Arbitrarily long paths follow. Thus no K exists with the two properties for H′.

This excludes arguments for existence working uniformly with just the listed closure properties. It does not exclude fixed points for H. In particular H′ is not claimed to validate unrestricted application of two handled terms or to be the actual operational definition of H.

## The same seed really does pass H

Write m⁺ for complete development and use the [usual triangle and cofinality laws](../research/claims/C006.md). A family of R-sorted terms at one fixed context and sort suffices if each member m satisfies m⁺ ↠ n for another member n. Indeed by monotonicity of complete development one can reach a member from the k-th development, by induction on k. Every finite reduct reduces to such a development. Prefixing any reduction into this family still gives H. There is no inference of typing by coinduction. Every endpoint has a finite derivation.

We construct the family in ★:★ with its single product rule. Use P and PP in the following formulas only as the C018 notation for powers, unrelated to the path bound.

    P X = X → ★                       σ x = x U τ
    U = ΠX:★. (PP X → X) → PP X      d x = τ (σ x)
    τ = λt:PP U. λX:★. λf:PP X → X. λp:P X. t (λw:U.p (f (w X f)))
    J p = Πx:U. σ x p → p x          Ω = τ (λp:P U. J p)

Write E(x) = Πp:P U. σ x p → p (d x). In R, τ:PP U → U and Ω:U. Raw reduction gives

    σ (d x) p ↠ σ x (λw:U.p (d w))
    σ Ω p ↠ J (λw:U.p (d w)).

### Normal parameters

All subscripts below denote finite syntactic constructions. A definition with free variables denotes an expression in those variables, with capture-free replacement when arguments are given. In particular Dᵢ(t) need not be normal when t is not a variable.

For x:U let D₀(x) = x. Given Dᵢ, let Kᵢ(w,X,f) be (Dᵢ(w)) X f with its first two head redexes contracted when i > 0. Set

    Dᵢ₊₁(x) = λX:★. λf:PP X → X. λp:P X.
                 σ x (λw:U. p (f Kᵢ(w,X,f))).

Thus Dᵢ(x) is normal of R type U and convertible to d iterated i times on x. Indeed K₀ is a variable spine, and for i > 0 we only rename the first two variables of a normal body. Its R type is PP X, by exact substitution of the variables X and f into that body. Abstract and apply σ x. For convertibility expand d and use the two raw equations above, or induct from dⁱ⁺¹ x ≡ dⁱ (d x) by the first equation. In the induction use σ (Dᵢ(x)) p ≡ σ x Lᵢ(p) from the preceding stage, where L is defined below. Let O be the normal form of Ω obtained by the two outer substitutions and contracting R₀ x in the consequent of J (the other use of R₀ is an argument). Explicitly, with R₀ = λw:U.p (f (w X f)) in the displayed scope,

    O = λX:★. λf:PP X → X. λp:P X. Πx:U. σ x R₀ → p (f (x X f)).

It has R type U by direct formation. Put

    L₀(p) = p                        Lᵢ(p) = λw:U.p (Dᵢ(w)) for i > 0
    Jᵢ(p) = Πx:U. σ x Lᵢ(p) → p (Dᵢ(x))
    Eᵢ(x) = Πp:P U. σ x Lᵢ(p) → p (Dᵢ₊₁(x))
    Qᵢ = λx:U. Eᵢ(x) → ★            δ = Q₀.

For variable arguments these are normal and have their displayed formations in R by direct use of Dᵢ. The raw equations give σ (Dᵢ(x)) p ≡ σ x Lᵢ(p), Jᵢ(p) ≡ J (Lᵢ(p)), Eᵢ(x) ≡ E(Dᵢ(x)), Qᵢ ≡ Lᵢ(δ). At index zero no eta conversion is intended.

### Two normal operators

Use g↑ = λw:U.g (D₁(w)) and S c = λp:P U.c L₁(p), normalizing the occurrence of d w in the original C018 operation S. Define

    Cᵢ = λp:P U. λh:Jᵢ(p). h O h↑
    Hᵢ = λx:U. λy:σ x Qᵢ. λc:Eᵢ(x). frame(c δ y (S c))
    Mᵢ = Cᵢ δ Hᵢ Cᵢ₊₁.

Cᵢ, Hᵢ and δ are normal. Use only the following convention about convertible assignments. Given a function at a type convertible to a product and an argument at a type convertible to its domain, join the two product representatives and then join the domains. Reduce both assignments before applying. The result is convertible to the indicated instance. **For abstraction we always exhibit a sorted assignment of the body.**

* For h:Jᵢ(p), h↑ gets the product over w:U with body assignment (σ (D₁(w)) Lᵢ(p) → p (Dᵢ(D₁(w)))). This assignment is sorted by exact substitution in the open arrow. The product is convertible to Jᵢ₊₁(p), hence to σ O Lᵢ(p). Apply h O to h↑ by reducing only the function domain and the argument assignment. This keeps p (Dᵢ(O)) as codomain. That expression has R sort ★ by exact substitution. Thus Cᵢ has R type Πp:P U. Jᵢ(p) → p (Dᵢ(O)).
* For c:Eᵢ(x), S c has the product over p:P U obtained by replacing the predicate variable in the open arrow of Eᵢ(x) by L₁(p). Its sorting again follows by exact substitution. This product is convertible to Eᵢ₊₁(x). Now c δ y has an assignment convertible to δ (Dᵢ₊₁(x)), hence to Eᵢ₊₁(x) → ★. The last application has R sort ★ by reduction to the literal sort. Its frame also has that sort, since the identity has the indicated arrow type. Therefore Hᵢ has R type Πx:U. σ x Qᵢ → Eᵢ(x) → ★, convertible to Jᵢ(δ).
* Finally Cᵢ δ Hᵢ has an assignment convertible to E(Dᵢ(O)) → ★. In E(Dᵢ(O)) the domain of the inner arrow converts to Jᵢ₊₁(p) by the equation for σ Ω and the result to p (Dᵢ₊₁(O)). So Cᵢ₊₁ is an admissible argument and Mᵢ has literal R sort ★.

### The cofinal family

S Cᵢ ↠ Cᵢ₊₁ and Hᵢ↑ ↠ Hᵢ₊₁. In the first equation substitution changes only the annotation on h. In the second it changes the annotations on y and c. The resulting annotations convert to the displayed normal ones, so reduce to them by confluence. The initial C018 seed reduces to M₀ by normalizing the three parameters and the final original step on c₀. In particular its original Δ reduces to δ, and the original step applied to a variable expression is the frame after one beta step.

The only redex of Mᵢ is Cᵢ δ. From Mᵢ⁺ continue the head computation. Substitution for h yields Hᵢ O Hᵢ↑ Cᵢ₊₁, then the frame of Cᵢ₊₁ δ Hᵢ↑ (S Cᵢ₊₁). This reduces to frame(Mᵢ₊₁). Complete development commutes with the frame constructor, including its weakened copies. Consequently the terms frameⁿ(Mᵢ), for arbitrary finite n and i, form the required family. This proves H for the seed and separates the two tests without any global EP assumption.

## Review and implication

An independent adversarial read checked the operator definitions, the typing of both open arrows and the cofinality argument. The normal and original step operations and the contraction in O have been distinguished explicitly. This is an ordinary proof, with the seed typing and raw unfolding in existing Lean work. No new kernel check of this argument is claimed.

A proof uniform in the local endpoint properties would give a model for H′ too, contradicting the seed. The cofinal family explains one way H can escape this obstruction. The next question is whether typed stages can be closed under exact substitution and subsequently matched to domain changes when new redexes appear.
