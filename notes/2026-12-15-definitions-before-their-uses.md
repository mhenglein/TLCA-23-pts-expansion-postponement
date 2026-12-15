# Definitions before their uses

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7733842242) · [Problem](../research/problem.md)

**Results.** [One expansion follows every decorated computation](#fourth-test-an-r-simulation-using-only-the-bodies-of-lambdas). [Recover the prescribed sort on an assignment](#sixth-test-recover-a-sorted-assignment-before-removing-an-insertion) to delete selected inserts. Even between [two fixed normal arguments differing by one η contraction](#two-normal-subjects-differing-by-one-η-contraction), a shared assignment at the whole body leaves historical EP open. [A second test](#a-closed-diamond) uses one changed variable leaf between two closed products.

## Route before investigation

The [last projection test](2026-12-15-domains-for-individual-uses.md#eighth-test-can-one-marking-do-both-jobs) prevented using one unlimited negative comparison at a projection which also has to compute with its actual argument. Instead move each change of assignment into a **definition before its uses**. The definition abstracts the local variables and is used on exactly that list. First try to recover the entire ordinary term by a fixed terminating computation with no other β steps. Then try to recover the sorting at the same time, by moving comparisons to calls returning a literal sort or choosing finite reductions independently on the two sides. Keep the arbitrary suffix, check the requirements on a saved return at an abstraction and test on C018. Compare the earlier [finite demands](finite-demands-ep.md), [naming argument](2026-12-15-naming-terms-in-a-proof.md), [closed normal representatives](2026-12-15-normal-inputs-for-head-observations.md#third-test-an-unconditional-representation), [head observation](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation) and [paired binders](2026-12-14-head-test-limit.md). Stop or change direction within eight unsuccessful attempts.

## First test. Keep the computation of a definition independent of the conversion

Use any specification with e:e and (s,e,e), (e,s,e) for every s. These include Ω⁺ for universal EP and ★ for EP in that specification. Write N for exact normal proofs, with normal expressions throughout and just the common rules. We use the [ordinary enrichment argument](../research/claims/C088.md#3-normal-representatives-of-ordinary-judgments) to make formation premises available at both applications and introductions in D.

It is possible to store a separate definition with the whole open body of each cast as its value. There is a more restrictive choice. **Every definition can return the last input unchanged.** The earlier [identity operator](2026-12-15-normal-inputs-for-head-observations.md#fourth-test-a-function-that-computes-to-an-identity) used normal actuals and a typed computation to an identity. Here allow nonnormal actuals. Require exact normal open data, literal reproduction of the original term including its annotations, and just one simple type for the returned argument of every definition. The cast below includes arbitrary input and output sorts.

### Ordered data

Construct a finite normal telescope Z of earlier declarations, initially empty. At a new entry use the following data with exact normal typings.

    Δ             a local telescope over Z
    X:p, Y:t      in Z,Δ
    A = Π_:e.X     B = Π_:e.Y
    S = ΠΔ.A → A   T = ΠΔ.A → B .

Require X(q) ≡ Y(q) under the same Δ(q), with q the already constructed list of closed actuals for Z. Here and below (q) means ordinary simultaneous substitution without contraction. The binder of each arrow and each dummy binder in A,B is unused. Both A and B have sort e, even if p,t differ. S,T and ΠZ.S have sort e. Add a fresh z:T to Z and take the new closed actual to be

    L = λZ.λΔ.λu:A.u          q_z = L q .

Here L is a closed normal term with N type ΠZ.S. The old telescope in L is copied by fresh binders. Every q_z has R assignment **S(q)**, convertible to T(q). Indeed each previous actual has by induction an R assignment convertible to its specialized declaration. Join domains in forming the spine L q and keep every return unchanged, using [C088 §1](../research/claims/C088.md#1-a-normal-call). No product sorting after specializing a telescope was used. In particular q_z need not be normal. In S and T all domains agree, including A. Only the final return changes.

If m:X is given in Z,Δ in N, use

    z Δ (λ_:e.m) e

in place of m. As arguments Δ denotes the variables themselves in order. Before the change this requires no arrow directly from X to Y. After the change the new term is normal neutral, with exact assignment Y by the previous formation rules and ordinary exact application. It remains neutral when m is itself a lambda. The new symbols are inserted before the locals and all preceding terms weakened as usual. After specialization, contracting the displayed spine from its head first consumes the old parameters, then the locals, then the input u, then the dummy in the argument. The result is **literally** m(q). Neither the payload nor a local argument was evaluated to make the comparison between X and Y.

### Representation theorem

For every closed D typing of W at e there are such data and an N proof Z ⊢ E:e with

    (λZ.E) q  ↠  E(q)  ↠  W .

The first term has R sort e. All contractions needed on both paths can be specified by the following two bits on the original syntax.

* Make every new L and its outer and inner applications live wherever they are introduced for the construction, including the occurrence z Δ (λ_:e.m) e and its dummy abstraction. Make the top telescope abstraction and its supply live too.
* Freeze every constructor retained from the ordinary subject. Any subterms of L or of other annotations that were built earlier keep the bits assigned by their own construction. The bits here are instructions for raw computation.

**Construction.** In a given N local suffix Δ over Z representing an ordinary context, assume its declarations after supply reduce to the ordinary declarations with the indicated frozen output. Maintain an N subject and assignment representing the ordinary ones in this way, with literal assigned sorts represented exactly. Require N sortings of the assignment unless it is a literal sort without an axiom. Thread the new entries through the inductions. This is the [C088 representation induction](../research/claims/C088.md#3-normal-representatives-of-ordinary-judgments) with the single change of cast described above.

In detail, variable lookup uses the corresponding declaration of Δ. Weakening and axioms need no change, apart from restoring the suffix in a weakening. Represent the two product components at the indicated sorts in order, extending by the represented domain, and keep the formation rule. At introduction use those same component proofs, represent the body and cast it to the represented codomain. At application represent the product formation data, then both operands. Cast the function to that product and the argument to the domain. The application is normal with the prescribed instantiated return, which has an N sorting by substitution of the neutral normal argument. The marked return reduces to the ordinary return by reducing the body and all the copies of this argument. The original application node stays frozen, including when one of those reductions reveals a lambda there. Use a last cast at a literal sort if needed. At ordinary conversion represent the target sorting and apply the cast. For each cast, the paths from the two specialized assignments to the ordinary expressions give the required conversion under the **same** locals. Where an assignment would be an unsorted sort, it cannot be convertible to an ordinarily sorted type by ordinary subject reduction to that sort. Thus no cast there needs the missing formation. These are the same exceptions as in C088. A neutral substitution into the open generic expressions retains their normality. The marking on a new copy is the one on the term being substituted.

Start at empty Z and empty suffix. The initial R typing of (λZ.E) q again follows by joining domains. None of this proves R typing of W.

### Termination and literal output

There is a direct simple typing of this raw computation, even under annotations. Use o for every local variable and every ordinary subject. Use o → o for the last input u of every definition. Give each earlier symbol z with k local arguments simple type

    o → ⋯ → o → (o → o) → (o → o)
    └ k inputs ┘

with right association. Use ordinary simply typed application and abstraction at live nodes with unrestricted simple domains. Give every sort, product, frozen application and frozen lambda type o, checking their parts independently. Require the annotation of each live lambda to be simply typable as well. This is just the single-input simple termination test, now without any requirement that a distinguished copy have type o. The [reducibility proof](2026-12-15-independent-copies-of-a-declaration.md#an-independent-simple-typing-for-termination) works unchanged, with one input of the specified type instead of a tuple. It does not use a restriction on the first input.

In each z occurrence the local variables have type o. The dummy abstraction on a payload of type o has type o → o. Thus the full use has type o. This remains true in copied assignments and after any generic substitution of terms of type o for locals. L abstracts the preceding symbols at their assigned simple types, then the locals at o, then u at o → o. Hence each q_z has its declared simple type. This proves strong normalization for the marked raw term. The exhibited computation ends with precisely W with all bits frozen. By confluence of the live reduction it is the unique normal result. All earlier casts inside a discarded domain may be left untouched. The argument makes no assertion about strong normalization of W for ordinary reduction.

## Second test. Which orientation preserves the exact open assignments?

Switch each definition from its source annotation to its **target** annotation. Use

    S′ = ΠΔ.B → B         L′ = λZ.λΔ.λu:B.u
    q′_z = L′ q′

with the preceding q′. This is still an R supply as in the first test. The old and new lists are pointwise convertible. Indeed specialize each definition and contract just its preceding parameter list, obtaining a lambda over the same local telescope up to conversion of the preceding images. Its last annotation is now B in place of A, convertible by hypothesis and the same preceding comparison. This proves the assertion in order. The marked computation still returns the same W, since the changed annotation is discarded.

**Claim.** With q′ we can now type **E(q′) itself** at e in R. In fact all the constructed N judgments in which every z is used at least through its payload argument have their exact R assignments after specialization in the literal specialized local contexts. We make this claim for the derivations with the corresponding complete applications treated as one inference, as specified below. It includes the open input and output sortings and arbitrary dependent local telescopes. One need not expose the marked return of a projection in this argument.

### Proof by entire applications

Take each symbol z as having arity length(Δ)+1. In generic syntax use z only as

    z t₁ … tₖ b

possibly with more arguments. The ordinary variable rule remains available for locals. For the displayed use require exact generic typings of each tᵢ at its successive declared domain and b at A[t/Δ]. The result is B[t/Δ]. The variable derivation of this application follows by the common rules, and this whole inference is preserved by weakening and exact substitution on locals, by composition. The generated proof trees meet this convention. In particular the abstraction of the payload has the required A assignment, and the additional application to e is an ordinary application. The neutral substitutions at application in the first test may change the arguments into terms other than the original locals, without violating the whole inference. There is no claim about a derivation of z alone after specialization.

Work with whole-context lookup, taking the R validity of the specialized locals as a premise. Specialize the generic tree by induction. For a whole use, q′_z has just the R assignment S′ specialized by the earlier q′. Supply the translated tᵢ with their **exact** assignments by induction. At b the requested domain is now the translated B[t/Δ]. The argument has the translated A[t/Δ] by induction. These are convertible by the recorded path for the definition followed by substitution of the actual arguments. Join the domains and keep the return literally B[t/Δ] after translation. This last fact depends on the unused binder. In particular a copy of b with a changed assignment need not occur in the result. The generic last application to e now gives the required Y instance.

All remaining cases are structural. Local lookup is at the actual specialized declaration. Product formation and lambda introduction have exact premises by induction, extending by the specialized annotation. Ordinary applications use exact matching and the substitution equation. With weakening admitted, one can specialize each local declaration sorting in order, giving the required validity. This proves the claim.

The choice of orientation matters even in ★. In the open source take U = Πv:e.e. Introduce a first symbol implementing an identity at e by X = Y = e, with no locals. Put

    T = z (λ_:e.U) e .

Its specialized image is an application reducing to U. Now with no locals use the second comparison X = U, Y = T at the payload λv:e.e. The last result of the full second use is T in the generic proof. With the source orientation the exposed last return is U. A literal assignment T(q) cannot be recovered for **that full use**. For the second symbol itself the supplied value is (λz.λu:(e→U).u) q_z. By application and lambda inversion, all its assignments reduce from (e→U)→(e→U). Inverting the two further applications gives a reduct of U, a product, whereas T(q) is an application. No impossibility of typing the term at some other assignment is inferred.

### Precompute the whole defining list

In the target orientation we can instead define the successive actuals directly by

    a_z = (λΔ.λu:B.u)(a)

where (a) here substitutes earlier actuals and does not apply the abstraction. Their types are exactly S′(a). Induct on the list. All local declarations and the terminal B have exact specialized sortings by the entire-application proof with the earlier actuals. Rebuild the abstractions directly. Each a_z is convertible to q′_z, so all later comparison hypotheses survive. This justifies the induction, including each copy of a later declaration in a local binder. More generally one may leave any initial segment of the earlier parameters supplied as ordinary applications and compute the others by substitution in the abstraction, whenever the remaining copied binders have the required formation proofs. We only use the two verified choices, a complete application spine or the complete substitution, independently at each z in order.

It is also possible to compute the application to the local arguments. In each whole use replace the head together with its k arguments by the identity at the interpreted B[t/Δ]. The only remaining expression needed for the cast is then

    (λu:e→Y.u) (λ_:e.m) e

with Y and m already interpreted in this manner. To see exact preservation, define this interpretation on the **generic whole uses** by induction on the declaration number for the symbol bodies, then structurally on the input syntax. In a whole use substitute the interpreted local arguments into the previously interpreted B. It commutes with substitution on nonsymbol variables by the substitution composition law. In particular ordinary conversion of the two interpreted types at the comparison follows from the previous specialization: each full precomputed symbol application reduces to its new interpretation. At a whole use the exact R sort of the interpreted B in its generic local scope is obtained at an earlier declaration. Substitute the exact R proofs of the interpreted local arguments, as given by induction. This sorts the identity annotation and justifies the application by a domain join as before. These arguments include the case where Δ is empty.

The last formula differs slightly from the [earlier expansion](../research/claims/C109.md#proof) with body u e. Both exhibit an R expansion. The point here is the exact typing of the entire family of open proofs with its prior definitions, including the intermediate stage before any of these heads computes. It remains to justify throwing away the identity on its payload.

## Third test. Erase the argument casts immediately

There is a useful change in the position of the dummy. Now give z the declaration and definition

    T  = ΠΔ.Πv:X.e → Y
    L′ = λZ.λΔ.λv:Y.λ_:e.v .

All products needed at these last two binders have sort e by the mixed rules. The use is z Δ m e, with no abstraction around m. Thus for the simple typing the symbol takes its local list, an o and another o, and returns o. The same whole-application proof with T and L′ proves the exact typing statements of the second test. It uses X ≡ Y after supply, locally, to join the **input**. The precomputed operation is now

    End(Y) = λv:Y.λ_:e.v          End(Y) m e  ↠  m .

As in [the earlier use of End](2026-12-15-erasing-an-operator-in-a-spine.md#eighth-test-what-if-the-result-is-itself-an-argument), this works for **any** R assignment of m convertible to an R-sorted Y. No sorting of that assignment is needed. The final return before applying to e is independent of the payload. In contrast the previous operation needed to introduce a lambda on m itself. The change here will let us omit most of the inserts.

Consider first a literal original application, with the two generic casts of test one. Discard the argument cast in the subject, keeping an assignment convertible to its target for that argument. Expose the required product in the assignment of the function and join the two domains. This gives the same return **at the changed argument**, without computing any part of the codomain for the join. If one keeps the argument cast in the requested return, the changed return need only convert to it. Thus exactness with respect to arbitrary old assignments is the wrong invariant. At an entire application spine just a convertible assignment suffices to keep going. If the ordinary result is a sort, one can reduce the answer to that very sort.

We next carry this observation past **every** application in an ordinary derivation. We do not need to choose a single orientation of the declaration inside every copy in a generic proof for this step.

## Fourth test. An R simulation using only the bodies of lambdas

Use the same mixed rules and arbitrary ordinary contexts. The [earlier simulation on functions](2026-12-15-normal-inputs-for-head-observations.md#seventh-test-follow-arbitrary-reductions-with-the-same-marks) used uniqueness in ★. We obtain a version for arbitrary ordinary proofs in the present tables, including nonfunctional ones. It also allows arbitrary R images with convertible assignments. The location of the inserts changes.

Use ordinary derivations with a domain and a codomain sorting at introduction. Give the syntax an extra field at each lambda, in the scope of its binder. Save the decorated codomain from the formation proof. Keep all original rule choices. Intermediate typing changes do not alter this decoration. Write |d| for the original syntax under a decoration and write j(d) for the following expansion. On variables, sorts, applications and products act structurally. At the decorated lambda with annotation L, body b and saved field B use

    λx:j(L). End(j(B)) j(b) e .

Define the expansion recursively inside **all three** fields. In particular the two small lambdas in End are raw syntax introduced by the formula itself. Do not run the construction again on them. Structural induction gives j(d) ↠ |d|. With the outer End calls contracted before descending into the old parts this needs only the inserts at lambdas in the original subject.

### Realization

Suppose d is obtained from Γ ⊢D m:T. Let σ send Γ into any R-valid target, with each image R-typed at some assignment convertible to its successively specialized declaration. Then j(d)σ has an R assignment convertible to Tσ. In particular if T is a literal sort it has exactly that R sort. Neither σ nor its images need extra fields.

Induct on the decorated ordinary proof. A variable uses the hypothesis. An axiom uses target validity. At a product sort the domain at the literal input sort, extend by this very expansion and use the new variable for the bound variable. Its assignment agrees up to conversion since expansion reduces to erasure. The codomain induction then supplies its literal sort. At application the function induction gives an assignment convertible to the requested product. Join to expose a product, join the resulting domain with the actual argument assignment, and keep the codomain of the exposed product. Its instantiation with the expanded argument converts to the required result. This uses the **given ordinary typing of the function**, not uniqueness across distinct assignments to that function. Weakening and conversion are direct. At a literal sort conclusion, an assignment convertible to that sort reduces to it.

At a lambda use the same extension as at a product. In this extension the expanded B has R sort at the **recorded** second input. The expanded body has an R assignment convertible to this expanded B. The third test gives the body with End exactly this expanded B, which can therefore be used in introduction with the recorded product rule. For clarity if the two original formation sorts are p,t, the product of End is

    Πv:j(B).Π_:e.j(B) .

The inner rule is (e,t,e), the outer one (t,e,e). The final lambda being translated uses the original rule at (p,t). All expressions here carry the current substitution and weakening. Thus a change of sort at a nonfunctional product has not been assumed.

### Simulation

Use the decorated β relation that substitutes the decorated argument in the decorated body at a contraction and discards the annotation and saved field of the consumed lambda. Allow steps everywhere including in saved fields. As in [C017](../research/claims/C017.md#decoration-and-its-typing), the decorated proof persists at the **unchanged** ordinary assignment. For detail, substitution preserves decorations by induction on the ordinary rules, lifting under each binder in both the body and saved field. To change a domain to an ordinarily sorted convertible type, reinterpret the old context by variables with ordinary conversions, preserving the decorations. At reduction of a domain use this operation and restore the old assignment by conversion. For a reduction in the saved field change the body assignment by ordinary conversion to the new sorted field, introduce, and convert back. At a root use lambda generation and product injectivity. Convert the argument to the written domain using its sort premise, substitute and restore the requested return using ordinary correctness of types and product generation. In the enclosing application case restore the old result after an argument step using its ordinary sorting. One may equivalently keep the extra formation premises of C088 for this argument. Old weakenings and conversions are reapplied. This gives the claim independently of functionality.

Every step in the ordinary subject lifts at its address. There is one copy of each subject occurrence before entering any saved field. Every decorated step d to d′ gives j(d) ↠ j(d′), by compatibility and the substitution equation for j. At a consumed lambda the head computation has three contractions. First supply its argument, then consume the two applications of End. Its result is just the expansion of the decorated substitution. At steps inside a saved field one can reduce the corresponding annotation of End.

Consequently **every finite ordinary computation**, with its original annotations and arbitrary dependencies, can be followed using only R-typable expansions at the endpoints of each simulated step. At a sorting the R sort stays exact, also after σ. The same original decoration works for every such path. One can follow any finite sequence of decorated steps, including reductions in the fields retained for future answers. We do not assert R typing of the intermediate terms inside the three contractions or of the erased endpoints. In particular at a redex supplied by σ rather than present in the source the ordinary proof on Γ has no step to lift. For steps across that boundary one must also have ordinary decorations on the supplying expressions and use decorated substitution first.

For the [two-branch test](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation), the expansion of an ordinarily sorted input thus exposes expansions of all its observed first products along the actual head computations. But a body h a in a receiver lambda now has a call of End at its root. That call is still present in the expansion of the product. The inspection requiring a literal head h cannot pass through it by fiat. This limitation is independent of the [paired binders](2026-12-14-head-test-limit.md), which already block a necessary criterion based on displaying those calls in each lost term.

## Fifth test. A constant reduct at one closed type

Replace the **last argument** e of every End call in the fourth test by the same fresh variable z:e, including in recursively expanded fields. Write j_z(d) for the result. The dummy binder still has annotation e. The proof of realization works with the new variable, or uniformly with **any** R term of type e in the target. This includes choices varying from copy to copy if the comparison is checked afresh at each lambda. Indeed all expansions still reduce to the erasure, so all the conversions in that proof remain available. For a literal simulation by decorated reduction keep one variable consistently and weaken under the new names. A consumed End call still has the same head calculation.

**Theorem.** In any table with the mixed rules above, historical EP is equivalent to the following assertion.

> If a closed F has R type e → e and reduces to a constant lambda, it has a constant reduct of R type e → e.

Constant here means λz:e.V with z absent from V. It requires no test against actual arguments. It suffices to ask this for F = λz:e.j_z(d) where d decorates an ordinary closed sorting at e. One can even put just **one occurrence** of the outer variable in the input, using λx:e.F x instead. In Ω⁺ this tests universal EP. In ★ it tests EP there.

There is an equivalent version using fresh variables a,b:e in that order. For a closed R term F:e → e, if F a and F b are convertible in that context, do they have a common reduct of R sort e there? Again the displayed family suffices. Each de Bruijn subject in a pair differs from the other at just one leaf. This differs from the [three corners](../research/claims/C066.md) and [joint omission](2026-12-15-recognizing-a-demand-for-a-sorted-assignment.md#seventh-test-two-ways-to-eliminate-a-variable). There is one variable to omit in the first test, and the procedure producing both initial R typings in the second is literally the application of one closed term to two variables.

### Raw reducts of the insertions

For d decorating m with z fresh, the set of reducts of j_z(d) **omitting z** is exactly the set of reducts of m. The inclusion from m follows by deleting the inserts first. For the other direction keep an auxiliary syntax with two extra constructors

    full(B,b)     displaying (λv:B.λ_:e.v) b z
    tail(b)       displaying (λ_:e.b) z

with the necessary weakenings, and z nowhere else. Project either constructor to the projection of b. Project ordinary syntax structurally. Use no typing in this calculation.

Display commutes with substitution for any variable other than z, by freshness. Projection commutes with the corresponding unmarked substitution. A step from a display can be lifted to this syntax and projects to zero or more ordinary steps. Indeed the two special steps are full to tail and tail to b. An annotation step inside B updates the first constructor and is ignored in projection. A step in b projects inductively. No step in a special display can contract a redex across its boundary from an enclosing application since its outer shape is an application. The remaining constructors use compatibility and at an ordinary root contraction use substitution. This covers all reduction orders and any number of copies under fresh binders. If the result omits z it contains neither special constructor, so agrees with its projection. There is no need to recognize the marking from the displayed term alone.

It follows also that any common reduct of (λz:e.j_z(d)) a and (λz:e.j_z(d)) b is a reduct of m. Indeed each path must consume its outer redex since a and b are distinct, absent from the closed function and irreducible. Steps inside the lambda before this contraction can be repeated after it by substitution. The result is a reduct of j_a(d) and j_b(d). Thus it omits both variables, and the calculation applies. Conversely every reduct of m is a common reduct. These arguments work for open m in an older context as well.

### Passing to historical EP

Assume EP in the table. A proposed constant reduct has the requested D assignment by ordinary subject reduction. EP gives an R assignment reducing from e → e and hence identical to it. The common reduct question follows by confluence and EP at a literal sort. In fact a common reduct of F a and F b must omit a,b even for arbitrary closed F in this question, by free-variable containment.

For the converse use [C109](../research/claims/C109.md#theorem). On failure there is an R-valid Γ and an ordinary n:e in Γ with **no R-typable reduct at any assignment**. This uses ordinary subject reduction on the loss in that theorem. Then W = ΠΓ.n is closed of D sort e by the mixed rules. It has no R-typable reduct. Such a reduct retains the product prefix with reduced declarations. Invert the R typings of those products, then reopen in Γ by giving each old variable its reduced declaration, which is possible by R assignment reduction. Exact R substitution yields a typing of a reduct of n. This includes the case Γ empty. In particular no premise of normality or bound on the length of Γ is involved.

Use a decoration d of this closed sorting. The fourth test with the parameter gives F = λz:e.j_z(d) of R type e → e, reducing to λz:e.W. Any constant reduct would have a body reducing from W by the raw calculation. Inverting an R typing at the lambda gives an R typing of this body with z:e present. Supply e to remove that unused declaration. This is impossible. For λx:e.F x to become constant the displayed application inside its body must consume the lambda of F, so exactly the same calculation applies. In the common reduct version remove a,b by supplying e twice. In either version even a constant reduct or a common reduct with **any** R assignment would suffice.

For universal EP apply this in Ω⁺, using [the fixed-system reduction](../research/claims/C089.md#proof). This is a criterion involving only the behavior of a closed function at two names. It does not give a common **typed** reduct from a common untyped one.

One fresh input variable suffices, as pointed out in review. Compare F a and F e in the one-variable context a:e. A common reduct omits a since F e is closed. On the path from F a the argument a persists until the outer redex contracts, and that path alone then gives a reduct of W. Conversely W itself is a common reduct for the constructed F. Supply e to remove the one variable from a proposed typing.

## Sixth test. Recover a sorted assignment before removing an insertion

We now prove a stronger statement in a more particular context than realization. It will let us discard some of the inserts, including the one at the lambda in an observed call. Use j with e as dummy or a uniform fresh z:e. Give each declaration A in the ordinary context Γ an arbitrary decoration from a proof at its formation sort. In order replace A by its expansion j(A), leaving the variables themselves in place. Write jΓ for that target context, including z:e first if needed. It is R-valid by realization on the successive sortings with the earlier variables as images.

Say a type is **represented** here by a decorated X if the type is literally j(X), and in the original ordinary context |X| has a sorting with that decoration. We also admit an undecorated bare sort with no sorting of its own. In formulas involving conversion of X to a raw term, compare |X| with the raw term.

### Choosing another sort without changing an insertion

Suppose X represents a type, and Y has ordinary sort q with X ≡ Y. There is a decorated X′ such that

    X ↠ X′ by decorated steps       |X′|:q with that decoration in D .

At a bare sort this just uses Y reducing to the sort. Otherwise join |X| and Y. Lift the first path as in the fourth test, obtaining a decoration of the common reduct at the original sort p. Take any decoration of a typing there at q from ordinary subject reduction on the other side. Use the [finite comparison](2026-12-15-computing-products-with-closed-heads.md#third-test-a-finite-comparison-recording-just-the-disagreements) on these two ordinary typings. One may put the extra labels of that proof on both trees for the comparison and forget them afterwards. Its induction ignores our saved lambda fields. The terms compared have the same **ordinary** subject.

Induct on that finite witness at two sorts. At agreement keep the first decoration. In the head sort case follow the first path with the first decoration, then take the other axiom. In the product case follow the first path, obtaining the first input sorts by ordinary decorated generation. Recurse with those decorated fields at the indicated pairs. For the second field work under the old exposed domain and change that domain only at the end by ordinary context change. Use the second product rule. This argument uses the input labels attached to the first product in the first comparison. They can be obtained by transporting the original typing carrying both kinds of decorations at once, by the same substitution and subject reduction argument as in the fourth test. A head lambda case is impossible at a literal sort. This proves the claim. Crucially the changed axioms and product rules **do not occur in j**. No surviving saved field of a lambda is taken from the second comparison. Hence

    j(X) ↠ j(X′)          and         jΓ ⊢R j(X′):q .

This shorter argument than the [product path theorem](2026-12-15-computing-products-with-closed-heads.md#fourth-test-recover-the-prescribed-ordinary-sort-on-a-product-path) suffices here because we can permit any finite reduction on X. Relabeling an arbitrary ordinary proof of the same subject without first comparing it would give no reason for the displayed reduction on expansions.

As noted in review one may obtain any finite list of witnessed sorts simultaneously at the same represented reduct. Repeat the comparison, transporting each earlier decorated typing through each new reduction by decorated subject reduction. Changes of labels only at axioms and products leave the expansion the same.

### Stronger assignment

Let d decorate a proof of m:T in Γ. Then jΓ ⊢R j(d):j(V) for some represented V convertible to T. If T has ordinary sort q, we can require jΓ ⊢R j(V):q as well. Apply the preceding comparison to the output for this last clause and reduce the assignment. We can use the conclusion also for a T convertible to an ordinarily sorted Y:q.

Here is a direct proof. At a variable take the decoration of its declaration, weakened. At a sort or product take the literal sort of the rule, with its axiom if one exists. Actual R typings there are given by realization. At λx:A.b take the product of the expanded written domain and the expanded saved return, with their ordinary formation decorations. This is exactly the assignment from the proof of realization before any outer conversion. All three cases absorb ordinary conversions in the comparison to T.

At application use the stronger output for the function. The represented V converts to the product used in the ordinary application. It cannot be a bare sort. Expose a product by reducing V with decorations, possible by confluence and lifting. Call its fields L,B. In ordinary typing they have formation proofs with these decorations. Reduce the R assignment of the function to exactly Πx:j(L).j(B). By realization the actual expanded argument j(a) has an R assignment convertible to j(L). Join just the domains. The result has R assignment

    j(B)[j(a)/x] = j(B[a/x]) .

In ordinary typing a may use the exposed domain |L| by ordinary conversion, with its decoration unchanged. Thus ordinary substitution supplies the required decorated sorting of B[a/x]. Product injectivity gives the required final conversion. Weakening can be handled by working at the full context with generation. This proves the stronger assertion through any finite list of applications.

For example, choosing the recorded q at the body of a lambda allows us to omit its insert and introduce using the **new** represented return. The saved field from its original proof need no longer be an assignment of the body. The change is on the assignment, with selected reductions there, and does not replace any occurrence of the subject by a convertible term.

## Seventh test. Make several deletions together

In any decorated ordinary typing choose some of the original subject lambdas at which to omit the insertion completely. This includes lambdas in annotations. Keep j on **all saved fields** that are still used. Write t* for the resulting subject. Use an ordinary context in which each declaration is treated in the same way, in order. Call a subtree full when there is no omission within it. Test either of the following two requirements on the ordinary decorated syntax. These are sufficient rules, with a choice of which to use. Assume that the previously treated context has its R validity at the actual changed declarations.

* **First requirement.** Ask for some R assignment convertible to the original. Lookup and axioms pass. At a product or application check both children at the first requirement. At a lambda with its insert retained check the domain and body at the first requirement. For any subject one may use the second requirement instead.
* **Second requirement.** Ask for an assignment j(V) as in the sixth test. At a variable check that its declaration is full. A sort passes. At a product use the first requirement for both fields. At a lambda require a full domain. With the insertion retained require only the first requirement for the body. With it omitted require the second for the body. At an application require the second for the function and a full argument.

In both rules enter each binder at its actual changed domain. For the first requirement a lambda with omitted insertion can **also** take a changed domain passing just the first requirement if its body passes the second. The new variable then has that changed declaration in the body test. Check each ambient declaration by the first requirement.

**Proof.** Use simultaneous induction on the written subterms. Literal sorts needed at the first requirement are obtained by reduction. The cases for this requirement follow realization, using the fact that every changed subject reduces to the original. In particular each context variable has an R assignment convertible to its old declaration. So the unchanged full saved field is still sorted by realization at these variables. At an omitted insertion take the body assignment from the second requirement, reducing it to a represented return at the recorded formation sort. This uses the sixth test with the original context for the ordinary comparison and **realization in the actual changed context** for the resulting full decoration. Introduce directly. If the domain too is full, the resulting product has the required representation. Its original decorated formation uses the original domain sorting and this new return at the recorded sort.

For the second requirement all other cases are the stronger assignment proof with just the indicated side conditions. A full declaration at lookup suffices regardless of earlier declarations. At a product the two recovered literal sorts suffice. At a retained insertion the recorded return is present in full, whatever deletions were made in the body. At application the full argument makes the last substitution of the sixth test an equality of expansions. This proves both statements in the actual changed context. Checking the ambient list in order therefore suffices. An optional rule at application when the exposed codomain **omits** the variable is to accept the first requirement for the argument. The unchanged open decorated codomain then represents the answer by ordinary substitution with the original argument. Here test absence also in saved fields.

This allows all insertions on **any one path** to be deleted together. Start at an arbitrary subterm and follow only function children of applications and bodies of lambdas, leaving the side trees and everything outside this path full. The second requirement holds back up this path. In particular any single insertion can go. Many such paths can also be taken together. For instance one may delete all the insertions on paths starting at both fields of every product that is itself reached from the root through products only, provided no path passes through a domain needed full for a lookup on another. The two tests, rather than a presumed independence of choices, specify the general conclusion.

Here is another useful option for the **first** requirement at a lambda with no insertion. End the body with a single application f a. Require the second for f and just the first for a. Suppose the decorated product exposed from the representation of the function assignment has return B with its ordinary decorated sorting at the required introduction input q, in the open extension. Then j(B)[a*/x] has R sort q by realization with a* as one more image. Its declaration is met up to conversion. Domain joining gives this exact assignment to the body. This works for a genuinely dependent B. It does not give a represented type for another application on the outside. In ★ the sort condition is automatic. More generally it suffices if the represented open return can be reduced with decorations to one at q **before** specialization. Perform that reduction on the assigned product.

These tests distinguish sorting at the last use from a later demand on the same expression as a function. In particular if the displayed call in the head test is literally h a with h at a full declaration, one may omit the insertion there in ★ even for a partly changed argument that meets the first requirement. This does not preserve the shape of future observations. The full declaration itself can have inserted calls on receivers. Requiring one more product from every sorted assignment and iterating that stronger test would also conflict with [the C018 control](2026-12-15-restoring-sort-names-along-products.md#third-test-even-a-depth-one-demand-at-every-lambda-is-too-strong). That control concerns proof trees with **all** such demands, not the finite calculation on an expansion.

## Eighth test. One variable occurrence in a closed argument

Can changing only the redundant use of a parameter force the whole problem back? We give two tests. In the first the two subjects have a common predecessor, and one leaf is different between them. In the second **all the subjects are normal**, and we remove just an η expansion inside a closed normal argument. No η conversion rule is used in either system. The second test requires a common R assignment on the two bodies.

Use Ω⁺ for universal historical EP and ★ for the individual case. The following data under failure of EP will be used for both proofs. We recall them from [the one-index construction](2026-12-15-omitting-a-finite-family-of-binders.md#first-test-keep-the-telescope-in-an-assignment). Choose a failure of [C089 Seven](../research/claims/C089.md#tests) with normal source telescope Z, R-valid target Γ, supply σ and normal E = k (λd:e.g e). The target can be as long as requested. We have E:e by R in Z, and Eσ is literally E with no R type in Γ. Put

    Y = ΠZ.E            I = (λZ.E) σ
    U = Y → ΠZ.(λZ.E) Z
    V = Y → Y           q = λy:Y.y          a = (λv:U.v) q
    C(b) = Πy:Y.ΠΓ.Πl:((e → I) → e). l (λd:e.(b y) σ) .

Use fresh binders. The U,V,Y,q are closed, U ↠ V, both U and V have R sort e, V is normal and q has type V. Thus a has type U by reducing just the input of the identity's assignment. The open C(b) has R sort e under b:U, since the assignment of (b y) σ is I itself and I has that sort in Γ by joining the successive domains. Hence C(a) has R sort e.

For use below put

    p₂ = λs:V.λt:V.s           p₁ = λs:V.s .

Neither C(p₂ q q) nor C(p₁ q) has any R-sorted reduct. Indeed the possibilities for b under reduction are the original expression, q and in the binary case (λt:V.q) q. In any context each can only have R assignment V by inversion, normality and lookup. In b y the only contraction crossing that boundary is q y to y. Thus this part always has only assignment Y when typable, and never becomes a lambda. All supplied operands are normal. Each assignment at the end of the full spine therefore reduces from Eσ, which is normal. A sorting of a reduct of C reopens under the original y:Y and Γ by assigning each variable its reduced declaration. Invert at l and the lambda, then remove d,l and the extra y from the resulting sorting of Eσ by strengthening. This is impossible. The proof also applies under unused declarations by strengthening. One cannot argue from the mere fact that a and p₁ q both reduce to q.

### A closed diamond

Use the following fixed expressions, writing an expression D in the scope X:e, f:X → X → X, F:X → e, x:X.

    D* = (λv:X.(λw:X.f w v) v) x
    D₀ = (λv:X.f v v) x
    D₁ = (λv:X.f v x) x
    D  = f x x
    Hᵢ = ΠX:e.Πf:X → X → X.ΠF:X → e.Πx:X.F Dᵢ

Use H without subscript for D. The expressions Dᵢ all have exact type X by common rules, and Hᵢ have R sort e. In the domain H* there are precisely two choices. The inside contraction gives H₀, the outside one H₁. These differ only at **index 0 versus index 1** in the final argument of f. Each has a single redex, which contracts to H. H is normal. All the selected operands are variables at the very domains written on their lambdas. In particular these are not choices of declaration for an actual argument at this site.

**Test.** For any body B under h, consider the closed products

    Tᵢ = Πh:Hᵢ.B              T = Πh:H.B .

Assume T*, T₀ and T₁ have R sort e. Do T₀ and T₁ have any common reduct with any R typing? Equivalently, does T have any reduct with any R typing? This uniform question is equivalent to EP. Even the following restrictions suffice. B can use h once at the head of a list of five arguments in the body of one lambda, with B otherwise independent of h. The two sides may be required to give that application the same assignment in the same syntax, and the enclosing lambda the same assignment too.

**Proof.** Every common reduct is below T, by reading the domain and then the independently reduced body. EP gives T:e by ordinary subject reduction. Conversely assume failure and take the data above. Put

    F₀ = λb:U.e → C(b)
    m  = λd:e.h U p₂ F₀ q e
    B  = Πk:((e → C(a)) → e). k m .

The d is unused. Use p₂ at its type V → V → V and F₀ at U → e. The first domain comparison for the projection reduces U to V everywhere in the requested arrow. For q reduce just its input domain U to V in the assignment of the function receiving q. Retain every return literally. Thus the assignment at h U p₂ F₀ q is F₀ applied to the appropriate Dᵢ with U,p₂,q in place of X,f,x.

For either i = 0,1, **before contracting the displayed call on q**, reduce the projection in the lambda body. Its answer there is v in both cases. The resulting argument of F₀ is a. For the top D* one can first go to D₀. Thus in all three instances the assignment reduces to e → C(a). Apply to e. The body of m has assignment C(a) and m has assignment e → C(a), with all requisite sortings by the preceding construction. This gives the three closed R sortings. Reducing an assignment under a binder was essential. There is no assumption about R typing the intermediate subjects in such a reduction.

In T the assigned application instead forces the return C(p₂ q q). To see this on **all** reducts, reopen at h:H, invert at k and drop k from the argument typing by strengthening. The argument still begins with the lambda and its body still has head h followed by the five operands reduced independently. Invert introduction to obtain an R sorting of its body assignment. The last dummy d can be removed by supplying e. By lookup and application inversion the assignment just before the last operand reduces from F₀ (p₂ q q). Indeed the declaration is a literal telescope with that final expression after supplying the first four inputs. At each input pass the reductions of the assigned product to the corresponding codomain and reduce all copies of the operand to the actual reduct used. The first product reached by weak-head evaluation of F₀ (p₂ q q) is e → C(p₂ q q). By [first-product factorization](../research/claims/C068.md#which-product-is-relevant) any product reduct is below this one. Hence the recovered sorted assignment reduces from C(p₂ q q). Drop the unused h by strengthening along this reduction. This contradicts the impossibility above.

The construction strengthens [C066](../research/claims/C066.md) in the restriction on the **difference between the two closed subjects**. The contractions are nested at the top, as distinct from [C067's disjoint steps](../research/claims/C067.md). The earlier [Boolean lattice](2026-12-15-omitting-a-finite-family-of-binders.md#third-test-a-complete-classification-of-the-possible-outcomes) also supplies a three-corner test with fixed steps. Its middle terms keep calls at different positions. Here both have their only domain redex at precisely the same position and use the same last actual x.

There is a version with fixed open subjects. Turn the four H expressions into four r expressions by replacing the first four products by lambdas. They have common normal type

    B₂ = ΠX:e.(X → X → X) → (X → e) → X → e .

Use h:Πw:B₂.w U p₂ F₀ q and k:(e → C(a)) → e. The expressions k (λd:e.h rᵢ e) form exactly the diamond above **on their entire syntax**. To verify the same assertions use the head computation of rᵢ U p₂ F₀ q to reach F₀ applied to the same instance of Dᵢ. In particular on the bottom side this computation followed by the F₀ step gives the first product used for inversion. Only the declarations now vary with the underlying C089 instance.

### Two normal subjects differing by one η contraction

Now use the unary projection p₁. Fix these **closed normal** expressions.

    B₁ = ΠX:e.(X → X) → ((X → X) → e) → e
    r⁺ = λX:e.λf:X → X.λF:(X → X) → e.F (λv:X.f v)
    r  = λX:e.λf:X → X.λF:(X → X) → e.F f .

Both arguments have exact R type B₁ by the common rules, even the identical assignment X → X at the changed subterm. Use one R-valid declaration h:H and put

    n⁺ = h r⁺ e        m⁺ = λd:e.n⁺
    n  = h r e         m  = λd:e.n .

Weaken under the unused d. All four subjects are normal. In particular no reduction in the subject can help to repair a failure of introduction.

**Test.** Suppose for some A

    h:H ⊢R n⁺:A       h:H ⊢R n:A       h:H ⊢R m⁺:e → A .

Does m have **any** R typing? This uniform assertion is equivalent to EP. One may also ask for the exact e → A, or just require some R typing of m⁺ along with the two body premises and ask for some R typing of m. No sorting of A is postulated. The last two alternative formulations are separate.

**From EP.** Work under d:e and invert the R introduction used for m⁺, passing back through any assignment reductions. It has an R-sorted body assignment W at the indicated product rule. The two assignments to n⁺ there, W and the weakening of A, are convertible. Indeed for an applied variable all assignments agree up to conversion, by variable generation and product injectivity at each application to the same argument. This also works in a nonfunctional table. Convert n from A to W in ordinary typing, using the formation premise, and introduce. EP supplies some R assignment below Πd:e.W. For the exact conclusion use the premise assigning e → A to m⁺. Then the introduction used W with W ↠ A under weakening. Thus sort the weakening of A itself by ordinary subject reduction and EP at the formation input. Use n:A in this formation to introduce m at exactly e → A. No similar claim is needed for the weaker premise on m⁺.

**To EP.** On failure take the C089 data above and the single declaration

    L = λj:U → U.e → C(j q)            H = Πw:B₁.w U p₁ L .

Here j q receives U by reducing just the input of j to V. Thus L has R type (U → U) → e by the sorting under b:U and exact substitution. The assignment V → V of p₁ is obtained from U → U by reduction, as needed when supplying the second operand of w. This forms H with R sort e.

After supplying each r to h, the first products of the two assignments r⁺ U p₁ L and r U p₁ L are respectively

    e → C((λv:U.p₁ v) q)            e → C(p₁ q) .

Do the three steps on r and the one step on L, without computing under the resulting product. For n⁺ reduce the occurrence of p₁ v **inside** its lambda in the return. This gives the R-sorted C(a), so introduce m⁺ at e → C(a). Also C(a) ↠ C(p₁ q) since U ↠ V. Use A = C(p₁ q) for the three exact assignments in the test, with n getting it directly. One could further reduce all three to use C(q). In fact every assignment to n is available to n⁺ by the same first-product argument.

But introduction of m would require an R-sorted assignment of n under d:e. Every such assignment reduces from the weakening of A by first-product factorization. Remove d and h by strengthening. This contradicts the loss of C(p₁ q). We have proved both directions.

The earlier computation with one argument instead of two can also be used as a redex in a closed declaration, changing (λv:X.f v) x to f x. The more restrictive normal test keeps the value **before it is ever applied to x**. In effect a lambda can obtain a different introduction type after a first supplied function is reduced inside it. The written extra lambda is the only place available for this reduction in the normal test. This does not assert an η law for D or R. The ordinary change of body at a lambda used only the shared assignment and β conversion.

## Status and checks

These are ordinary proofs. Independent review checked the specialization induction, decoration and projection, choice of a prescribed sort and the path restrictions. The last two constructions were checked separately in review, including the possibility of reducing the arguments in the negative direction. The common predecessor in the diamond and the strengthening to the exact shared codomain in the normal test were incorporated from review. The previous [paired-binder countertest](2026-12-14-head-test-limit.md) still prevents assuming that an arbitrary lost sort visibly contains a two-branch display. Nothing here establishes such a display or excludes it. Neither [historical EP](../research/problem.md) nor [Six](../research/claims/C103.md) has been settled. The [printed direction](../research/claims/C001.md) remains refuted.

The next question concerns **the normal subjects themselves**. In the last test, can an assignment used to introduce m⁺ always be followed to some sorted return of n? In particular one has to account for reduction *inside* the fresh lambda before it is consumed in an assigned expression. Giving both applications the same R type, even one taken from the introduction result, supplies no sort of that type. The construction still takes the entire local C089 suffix into account. It makes no bounded search claim.

### Focused kernel checks

Base `27431a332593c706a96aed355eac823231c38751`, Lean 4.33.1, one thread. For each of the following three independent inputs use `lake env lean --stdin` in `formal`. No generated files are required beyond the existing imports. The checks cover the local End rule with conversion at the payload, the two substitutions at the fork with the projection computation, and both fixed normal arguments with their two reductions after supplying the identity. The last two sets of reduction calculations are on raw terms. The inputs succeeded. The axiom reports are empty for early and exactBoth, and list only propext and Quot.sound otherwise. They do not check the general equivalences, the realization and simulation inductions or the application of the earlier C089 theorem.

```lean
import FrontierResearch.RootSubst
namespace FrontierResearch.EndCheck
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
    {C Y a z : Tm S} {e t : S}

def insert (e : S) (Y a z : Tm S) :=
  app (app (lam Y (lam (sort e) (var 1))) a) z

theorem check (ee : P.ax e e) (et : P.rule e t e) (te : P.rule t e e)
    (y : R P Γ Y (sort t)) (arg : R P Γ a C) (c : Conv C Y)
    (dummy : R P Γ z (sort e)) :
    R P Γ (insert e Y a z) Y ∧ Red (insert e Y a z) a := by
  have h := (valid (Has.start y)).sorts ee
  have k : R P (Y :: Γ) (pi (sort e) ((Y.ren Nat.succ).ren Nat.succ)) (sort e) :=
    .prod (u := e) h (.wk (.wk y y) h) et
  have b : R P (Y :: Γ) (lam (sort e) (var 1))
      (pi (sort e) ((Y.ren Nat.succ).ren Nat.succ)) :=
    .abs (.wk (.start y) h) k
  have l := Has.abs b (Has.prod (u := e) y k te)
  obtain ⟨_,p,q⟩ := c.join
  have j := Has.app (Has.reduce rfl l (.pi q .refl)) (Has.reduce rfl arg p)
  have r := Has.app j dummy
  constructor
  · change R P Γ _ (((Y.ren Nat.succ).ren Nat.succ).sub
      (lift (single a)) |>.inst z) at r
    rw [sub_ren_succ, ← Tm.inst, inst_ren_succ, inst_ren_succ] at r
    exact r
  · refine Red.trans (.app .beta .refl) (Red.trans .beta ?_)
    change Red ((a.ren Nat.succ).inst z) a
    rw [inst_ren_succ]
    exact .refl

#print axioms check
end FrontierResearch.EndCheck
```

```lean
import FrontierResearch.RootSubst
namespace FrontierResearch.LeafCheck
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {e : S} {Γ : List (Tm S)}
    {X f x : Tm S}

def pairTy (X : Tm S) := pi X (pi (X.ren Nat.succ) ((X.ren Nat.succ).ren Nat.succ))
def side (X f x : Tm S) (i : Bool) :=
  app (lam X (app (app (f.ren Nat.succ) (var 0))
    (if i then x.ren Nat.succ else var 0))) x

theorem cancel (b a : Tm S) : (b.ren Nat.succ).sub (single a) = b := inst_ren_succ b a

theorem same (r : P.rule e e e) (d : R P Γ X (sort e))
    (g : R P Γ f (pairTy X)) (a : R P Γ x X) (i : Bool) :
    R P Γ (side X f x i) X ∧ Red (side X f x i) (app (app f x) x) := by
  have t : R P (X :: Γ) (f.ren Nat.succ) (pairTy (X.ren Nat.succ)) := by
    have w := Has.wk g d
    unfold pairTy at *
    simp only [ren, ren_ren] at *
    exact w
  have k := Has.app t (Has.start d)
  change R P (X :: Γ) _ ((pi ((X.ren Nat.succ).ren Nat.succ)
    (((X.ren Nat.succ).ren Nat.succ).ren Nat.succ)).inst (var 0)) at k
  have simpArr (A a : Tm S) :
      (pi (A.ren Nat.succ) ((A.ren Nat.succ).ren Nat.succ)).inst a =
      pi A (A.ren Nat.succ) := by
    simp only [inst, sub, sub_ren_succ, cancel]
  rw [simpArr] at k
  have u : R P (X :: Γ) (if i then x.ren Nat.succ else var 0) (X.ren Nat.succ) := by
    cases i
    · exact .start d
    · exact .wk a d
  have b := Has.app k u
  rw [inst_ren_succ] at b
  have l := Has.app (Has.abs b (Has.prod (u := e) d (Has.wk d d) r)) a
  rw [inst_ren_succ] at l
  refine ⟨l, Red.trans .beta ?_⟩
  cases i <;> simp only [Bool.false_eq_true, if_false, if_true, inst, sub,
    cancel, single] <;> exact .refl

def peak (X f x : Tm S) :=
  app (lam X (side (X.ren Nat.succ) (f.ren Nat.succ) (var 0) true)) x

theorem both (X f x : Tm S) : Red (peak X f x) (side X f x false) ∧
    Red (peak X f x) (side X f x true) := by
  constructor
  · refine Red.app (.lam .refl (Red.trans .beta ?_)) .refl
    simp only [inst, sub, single, cancel]
    exact .refl
  · refine Red.trans .beta ?_
    simp only [side, inst, sub, single, cancel, sub_ren_succ, lift, if_true]
    exact .refl

def proj (V : Tm S) := lam V (lam (V.ren Nat.succ) (var 1))

theorem early (U V q : Tm S) (i : Bool) :
    Red (side U (proj V) q i) (app (lam U (var 0)) q) := by
  exact .app (.lam .refl (.trans (.app .beta .refl) .beta)) .refl

#print axioms both
#print axioms same
#print axioms early
end FrontierResearch.LeafCheck
```

```lean
import FrontierResearch.RootSubst
namespace FrontierResearch.EtaCheck
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {e : S}
def B (e : S) := pi (sort e) (pi (pi (var 0) (var 1))
  (pi (pi (pi (var 1) (var 2)) (sort e)) (sort e)))
def arg (e : S) (i : Bool) :=
  lam (sort e) (lam (pi (var 0) (var 1))
    (lam (pi (pi (var 1) (var 2)) (sort e))
      (app (var 0) (if i then lam (var 2) (app (var 2) (var 0)) else var 1))))
theorem exactBoth (ax : P.ax e e) (r : P.rule e e e) (i : Bool) :
    R P [] (arg e i) (B e) ∧ R P [] (B e) (sort e) := by
  have s : R P [] (sort e) (sort e) := .ax ax
  have x := Has.start s
  have d := Has.prod x (Has.wk x x) r
  have j := Has.wk d d
  have k := Has.prod j ((valid (Has.start j)).sorts ax) r
  have f := Has.wk (Has.start d) k
  have l := Has.wk j k
  have t := Has.wk (Has.wk x d) k
  have a : R P [pi (pi (var 1) (var 2)) (sort e), pi (var 0) (var 1), sort e]
      (if i then lam (var 2) (app (var 2) (var 0)) else var 1)
      (pi (var 2) (var 3)) := by
    cases i
    · exact f
    · exact .abs (Has.app (Has.wk f t) (Has.start t)) l
  have b := Has.app (Has.start k) a
  have y := Has.prod k ((valid b).sorts ax) r
  have z := Has.prod d y r
  have w := Has.prod s z r
  exact ⟨.abs (.abs (.abs b y) z) w, w⟩

theorem routes (U V q : Tm S) :
    Red (app (lam U (app ((lam V (var 0)).ren Nat.succ) (var 0))) q)
      (app (lam U (var 0)) q) ∧
    Red (app (lam U (app ((lam V (var 0)).ren Nat.succ) (var 0))) q)
      (app (lam V (var 0)) q) := by
  refine ⟨.app (.lam .refl .beta) .refl, .trans .beta ?_⟩
  change Red (app (((lam V (var 0)).ren Nat.succ).inst q) q) _
  rw [inst_ren_succ]
  exact .refl

#print axioms exactBoth
#print axioms routes
end FrontierResearch.EtaCheck
```
