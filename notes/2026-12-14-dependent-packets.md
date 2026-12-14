# A finite list of observers cannot sustain the identity test on the indexed loop

14 December 2026 · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Review and replay](../reviews/dependent-packets.md)

Write D for ordinary typing and R for typing with only reduction of the assignment. Write ⇝ for weak-head β steps, stopping at a product, and ↠ for arbitrary compatible β reduction. We tested a construction for [Q036](../research/questions/Q036.md). A successful infinite sequence there would refute [historical expansion postponement](../research/problem.md).

The proposed construction feeds an indexed loop to a fixed expression M(p), called the observer. For example, M might extract a type from a package of types and a function. The following obstruction applies even if the package and extraction method change, subject to the stated representation.

## Results

Fix one closed operator F of ordinary type T → T and a closed type T of ordinary sort ★. In this section there is one sort. The negative results allow any axioms and rules on it. Use the indexed states Sᵢ defined below, with any closed δ. An observer is a finite expression ordinarily typable in p:T from which its input can be read back syntactically. Precisely, M[σ] = M[τ] implies σ(0) = τ(0) for any substitutions. A free occurrence of p suffices.

1. [At most one index](../supplements/persistent-sorting/PacketLoop.lean#L148-L169) can satisfy

       M(Sᵢ) ⇝ Πr:A. Πk:Z. k (λh:M(Sᵢ₊₁). ((λz:Y.z) h) ★).

   A,Z,Y can vary with i. As everywhere below, an expression placed under new binders is weakened past them. This is an upper bound. We have no example attaining it on the indexed loop.
2. [No finite list of observers](../supplements/persistent-sorting/PacketVisits.lean#L294-L316) can yield an infinite sequence Wᵢ = Mᵢ(Sᵢ) with

       Wᵢ ⇝ Πr:A. Πk:Z. k (λh:Wᵢ₊₁. b)

   where b contains h a or ((λz:Y.z) h) a, including under further binders, with h referring to the displayed binder. The observers can be selected in any order, with repetition. We do not require a typing of any Sᵢ in this exclusion. No normalization or uniform bound on head evaluation is assumed.
3. In ★:★ with the product rule, [the actual loop has R type T at every index](../supplements/persistent-sorting/PacketTypes.lean#L167-L205) for the canonical δ and R inputs T:★ and F:T → T. These typings even allow a shared open context. Separately, [permanent loss at an exposed product would already occur in all sufficiently deep finite open iterations](../supplements/persistent-sorting/PacketTypes.lean#L207-L238) in the sense below.

The first two conclusions concern written observations at the given indices. They do not allow reducing the inside of the displayed product, replacing an annotation by a convertible term, or starting the observation on a pre-reduced state. They leave arbitrary sequences in Q036 open.

## The loop and its typings

Use the terms U, σ, diag, shift, plus, step, lemmaH and omega from the [C018 loop](../formal/FrontierResearch/Loop.lean#L10-L40), with [source notes](../sources/README.md#a-looping-family-as-a-test-for-induction). The definitions for closed arguments are

    start(c,h) = c δ h (step c)
    C₀ = lemmaH                      Cᵢ₊₁ = step Cᵢ
    H₀ = λx:U.λh:(σ x) δ.λc:diag x. F (start(c,h))
    Hᵢ₊₁ = plus Hᵢ                   Sᵢ = start(Cᵢ,Hᵢ).

[The head equations](../supplements/persistent-sorting/PacketLoop.lean#L31-L62) are Cᵢ p h ⇝ h omega (plus h) and Hᵢ x y c ⇝ F (start(c,y)). In particular Sᵢ ⇝ F Sᵢ₊₁ by a nonempty path. This is a sequence of different terms.

For the typing assertion take δ = λx:U. diag x → T. For open inputs use [run](../supplements/persistent-sorting/PacketTypes.lean#L19-L57), shifting free variables under all new binders. First work in X:★, f:X → X. The [initial R derivation](../supplements/persistent-sorting/PacketTypes.lean#L98-L164) is checked by a finite certificate. The head equations and ordinary subject reduction give ordinary typings of later states. The two changing lambda arguments retain R typings by [precomposition](../formal/FrontierResearch/PairWitness/Stages.lean#L13-L37). Reassemble each application using ordinary generation, uniqueness and joining the domains. The resulting R assignment converts to X. As X is normal, it reduces to X. Exact R substitution of T and F now gives all the claimed typings, even for types without a normal form.

## A finite first computation

Here the specification can be arbitrary. Suppose each input σ(j) takes a nonempty head path to F σ(j+1), with F closed. Regard a free index j as a request for that input. If M[σ] reaches a product, [replay the computation symbolically](../supplements/persistent-sorting/Packet.lean#L46-L190).

* A visible β step stays a β step. If evaluation would enter index j, replace that occurrence by F (j+1), with j+1 denoting a new input variable. This consumes the whole nonempty path at that index. Under an application, act only on the function.
* Weak-head steps are deterministic. The actual terminating path gives a well-founded recursion even when a symbolic step consumes many actual steps. The result is a finite product P. The same M[τ] reaches P[τ] for every τ satisfying the finitely many demanded equations. Replay permits zero steps in these equations.
* The product is ordinarily typable in a finite context of distinct variables of the same type T when M and F have the ordinary typings above. At an input variable, F applied to the next variable has exactly T. Along the function side of an application the argument is unchanged. When a final conversion has a literal sort as target, join with that sort and use ordinary subject reduction on the sorting of the old type. This supplies the sorting needed for conversion, without assuming an axiom for every sort.

The last point is essential. It gives [one typed product before inserting any actual states](../supplements/persistent-sorting/PacketVisits.lean#L126-L149). Its number of free input slots bounds what later visits can read.

## Why two starting indices suffice

For i < j, put the two substitutions σᵢ(a) = Sᵢ₊ₐ and σⱼ(a) = Sⱼ₊ₐ side by side. Count one node for each application, product and lambda. The sizes of Cₙ and Hₙ grow by fixed positive increments c and h. The [whole state](../supplements/persistent-sorting/PacketLoop.lean#L74-L141) therefore grows by 2c+h per index, but its right child Cₙ₊₁ grows by just c.

For any fixed expression, plugging in the second substitution either leaves its size unchanged or increases it by at least (j-i)(2c+h). This remains true under lifted substitutions because bound variables are fixed. A variable cannot give the same two results as an application. Its right child would have to grow by precisely (j-i)c. The states at different indices also have distinct sizes. [Structural induction](../supplements/persistent-sorting/Packet.lean#L294-L414) now proves that if two expressions agree after both substitutions then they agree before substitution, including under binders.

Suppose the exact frame in result 1 appears at i and j. Use the same symbolic first product P at both starting positions. [Read back the displayed constructors](../supplements/persistent-sorting/Packet.lean#L224-L293). An input is an application whose last argument has positive size. It cannot give a sort, a binder, a bound variable, or an application to the displayed atom. It cannot fake a call headed by the newly bound k. The two substitutions therefore identify the symbolic annotation itself as M with its free input shifted one place, weakened past r,k.

[Replace slot a by the written iteration](../supplements/persistent-sorting/Packet.lean#L441-L540) F^max(n+1-a,0) p in context p:T, choosing n large enough for the finite trace. The required equations now take zero steps. The resulting ordinary head computation starts at M(Fⁿ⁺¹ p) and has annotation M(Fⁿ p). The two terms differ syntactically since M reads back its argument. Substitution p ↦ F p connects them. This contradicts [C039](../research/claims/C039.md).

## Why switching observers fails

Say that selecting the displayed annotation in result 2 is a visit. The call in the body may be direct or wrapped, at any depth. Start with an observer M seen infinitely often. The opening argument at one occurrence gives a single finite typed product P with N input slots, valid for every suffix of this stream.

Take two such starts. The actual first product at each start is P with that suffix plugged in. By [C046's recovery lemma](../formal/FrontierResearch/WrappedCalls/Frames.lean#L78-L101), a visit on the instance of an ordinarily typed, product-exposing term pulls back through any substitution by variables, sorts or applications. The selected open annotation has an ordinary sorting and can itself expose a product. At the next step one need not inspect a new input to make this true. Both starts select the same open annotation, since the head product and the position in it are unique.

[Repeat this argument](../supplements/persistent-sorting/PacketVisits.lean#L71-L104) for any positive number k of visits. The selected symbolic expression has at most the original N slots plus the 2k new binders. Suppose the observer at the two endpoints is the same L. Its input is the state k places after each start. Two-substitution injectivity forces the selected expression to equal L on slot k, weakened under 2k binders. Since L reads back this input, [scope forces k < N](../supplements/persistent-sorting/PacketVisits.lean#L165-L222).

Now fix k = N+1. Infinitely many starts use M, so two have the same observer k positions later. This contradicts the bound. The [finite-list proof](../supplements/persistent-sorting/PacketVisits.lean#L223-L289) uses no periodicity. For a general stream the same conclusion holds with the explicit separation hypothesis of that theorem.

## Recovering an R product on finite open inputs

Here no growth condition is needed. Let a closed F and a stream satisfy the nonempty head equations above. For M ordinarily typable under p:T suppose M(S₀) reaches a product, but **no product reduct of it has any R type**. Then [for every sufficiently large n](../supplements/persistent-sorting/PacketOpen.lean#L56-L92) such that some reduct of Sₙ has R type T in the empty context, M(Fⁿ p) reaches a product but has no R-typable product reduct in p:T.

The trace ensures exposure for all large n. If an open product reduct had an R type, substitute a reduct of Sₙ with the specified typing. The result still has product shape and has an R type by exact substitution. It is reached from M(S₀) by n unfoldings in its input, reduction of that input, then the given path. This proves the assertion without subject reduction for R.

For the [closed test](2026-12-14-short-context.md), suppose the first product of M(S₀) is e → J, the start has R sort e and no reduct of J has an R type. Any product reduct factors through this head product. Its R typing would give a typing of a reduct of J by inversion and removal of the unused binder. Hence the preceding argument applies. For the canonical loop in ★ with R inputs and M of R sort ★, we may begin at any stage. All sufficiently deep open inputs have R sort ★ while **every** product reduct would lack an R type. This is conditional. The proof gives no instance of such loss.

## A failed construction and its controls

Try to package two types and a cast by passing them to a continuation. Put

    P = ΠS:★. (ΠX:★.ΠD:★. (X → ★ → D) → S) → S
    pack X D c = λS:★.λk:(ΠX:★.ΠD:★. (X → ★ → D) → S). k X D c
    G(X,D,c) = Πk:((X → D) → ★). k (λh:X. (c h) ★)
    U p = p ★ (λX D c. ★ → G(X,D,c))
    V p = p ★ (λX D c. G(X,D,c))
    I X = λz:X.z .

The handlers bind X,D at ★ and c at X → ★ → D. The [Lean definitions](../supplements/persistent-sorting/PacketControl.lean#L16-L35) use the written applications of an annotated constructor.

* **A successful single observation.** Take X₀ = ★ → ★ and p₀ = pack X₀ ★ (I X₀). Then U p₀ exposes the exact product with annotation X₀ and the written identity. Repacking with U p₀, V p₀, I (U p₀) has R type P. [Concrete proof](../supplements/persistent-sorting/PacketControl.lean#L135-L149)
* **Repack before opening.** The operator λp:P. pack (U p) (V p) (I (U p)) [has no ordinary type](../supplements/persistent-sorting/PacketControl.lean#L59-L81). It would require U p ≡ ★ → V p at a variable p. Every reduct of the left side still has head p. The right side keeps its product.
* **Open before repacking.** Use F p = p P (λX D c. pack (★ → G) G (I (★ → G))). Now F has R type P → P. Each U Sᵢ has R sort ★. Yet [every reduct still has a weak-head step](../supplements/persistent-sorting/PacketControl.lean#L229-L281). In particular there is no product reduct.

For the last assertion both F p and U p can reduce to a term headed by p. Every finite iteration over a variable retains this property, excluding a product by confluence. A product on the real input would imply one on some finite iteration. To exclude a reduct to ★ as well, replace every raw occurrence of ★ by the inert product ★ → ★. This translation commutes with substitution and preserves head steps and reduction. It sends the claimed sort reduct to a product and preserves the variable-head test. Finally, a closed ordinarily sorted term cannot be a variable or a lambda. A closed application with no head step would have a function of product type with no head step, necessarily a lambda by ordinary generation. That would give a step.

## Limit

The obstruction concerns a finite collection of observations of one indexed stream. The open product transfer also applies to other streams, but does not prove that one of their finite open products can be typed. Can a successful chain require an unbounded succession of new observers even when its starting expression is fixed? The full problem remains open.
