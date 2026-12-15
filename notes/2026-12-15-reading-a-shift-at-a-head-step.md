# Reading a shift at a head step

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7741009617) · [Historical question](../research/problem.md)

**Result.** No two of the closed Fᵢ on the probe path convert. Even the applications fᵢ r and fⱼ s at distinct stages cannot convert for any two operands sustaining the raw probes. A successful ordinary operand would have to generate [arbitrarily many specified normal handlers at once](#eighth-test-what-must-already-occur-inside-the-operand). Lean checks the separation criterion. Its applications are informal. Historical expansion postponement remains open.

## Plan before investigation

A repeated assigned type on the [fresh probes](2026-12-15-finding-the-operand.md#sixth-test-what-can-repeat) would suffice for the ordinary fixed point of [C023](../research/claims/C023.md). Does the particular source used to compute those types allow such a return? In [C018](../research/claims/C018.md#a-loop-with-a-visible-identity), the selector takes a handler h whose domain J p changes at every step. Try to read that change on a path of exposed products before and after reduction. A common reduct could remove many steps, even at infinitely many future levels by copying a contracted expression. First compare traces by projecting forward through reductions as in [C038](../research/claims/C038.md). Test the proposed invariant under complete development of all redexes and at the [translated product](2026-12-15-carrying-a-value-at-product-formation.md#a-typed-input-calculation). Check what it implies for opening the actual supply, retaining the [paired-binder](2026-12-14-head-test-limit.md) boundary. Pivot within eight unsuccessful tests.

## First test. What survives a change of the expression?

Work in raw annotated syntax. A head step contracts the lambda beginning the left spine when it has an argument, leaving all further operands in place. Stop at a product without taking any step inside it. Record on each such beta step **the number of operands on the spine including the consumed operand**, and the actual consumed term. For example

    (λx:A.b) a u v   →   b[a/x] u v

has label (3,a). A filter is any predicate on labels preserved by reducing the consumed term with the number fixed. Say a term passes if its head steps reach a product and all their labels satisfy the filter. At an initial product the condition is empty.

**Passing persists under arbitrary compatible reduction.** For a step m → n with label (k,a), and m ↠ v, either n ↠ v or there is a step v → w with label (k,b), a ↠ b and n ↠ w. For a parallel round, inspect the head beta pair. If it is contracted the first alternative follows by substitution of parallel reducts. Otherwise the lambda is retained, the argument has a parallel reduct and all trailing operands retain their places. This gives the second alternative by contracting the remaining pair. Induct through the trailing applications, none of which is itself a redex at that point. These alternatives compose through arbitrarily many rounds. Now induct on the passing trace. In the second alternative the retained label still passes. At the last product, every reduct is already a product.

Requiring the presence of a particular step need not persist. For example use the looping family of [the cofinal calculation](2026-12-14-cofinal-families.md#cofinal-families-allowing-cycles) with g(t) = (λz:e.z) (Πx:t.e). At every level of the successive domain observations of the original term, the identity around that product has to be consumed. Contract it just once in the source handler before its copies are generated. No such use remains at any level. Counting repeated steps without a proof of persistence would not distinguish these convertible terms.

## Second test. Separate the two directions

Write δ for simultaneous complete development, reducing all redexes present at the start of a round, including under binders and in annotations. Use the [monotonicity](../formal/FrontierResearch/Development.lean#L8-L11) and [cofinality](../formal/FrontierResearch/Delay.lean#L7-L21) of its iterates. For a relation E on raw terms suppose that for every x E y the following two conditions hold.

1. Some filter passes on y and fails on x.
2. There are literal products U,V with δx ↠ U and y reaching V by head steps. Following the same finite word of literal domain and codomain choices in U,V gives another pair in E, **in that order**. No instantiations are performed under the binders. Even the empty word is permitted.

**Then no x E y are convertible.** In fact y cannot reduce to δⁿx. At zero use the first test. At n+1 the alleged reduction extends to δⁿU by monotonicity. By [head factorization](../formal/FrontierResearch/TwinStream.lean#L37-L45), V reduces to that very product. Complete development commutes with literal product formation, so projection through the common word gives the forbidden reduction at n on the next pair. Finally, a common reduct of x,y would reduce to δⁿx for some n by cofinality.

A different choice of filter is allowed at each stage. The left side pays for one development per stage. The right side must use the actual head path, without any cleanup inside its endpoint. In particular the test works when **both** inputs need head contractions, unlike [the criterion in C038](../research/claims/C038.md#1-the-descent-test). A Lean check of the full criterion is below.

## Third test. The original selector

Use the [normal parameters](2026-12-14-product-depth.md#normal-parameters) of the C018 computation in ★. Use e for the sort and O only in this note for the normal form of Ω there. Write P X = X → e, σ x = x U τ, and Q = Q₀ = λx:U.E₀(x) → e. Use the step giving Πz:t.e on input t. Take these **normal** parameters, with the operation on t already substituted.

    Cᵢ = λp:P U.λh:Jᵢ(p).h O h↑
    Hᵢ = λx:U.λy:σ x Qᵢ.λc:Eᵢ(x).Πz:(c Q y (S c)).e
    Mᵢ = Cᵢ Q Hᵢ Cᵢ₊₁
    h↑ = λw:U.h (D₁(w))           S c = λp:P U.c L₁(p) .

These have the ordinary typings of that computation. Only the choice of the normal step at sort e changed, and it has sort e in the open input t:e. The facts used below are S Cᵢ ↠ Cᵢ₊₁, Hᵢ↑ ↠ Hᵢ₊₁ and the separation

    i ≠ j      implies      Hᵢ ≢ Hⱼ .

Indeed the second annotations have variable head x applied to U, τ, Qᵢ or Qⱼ. The normal predicates Qᵢ differ. In the final occurrence p (Dᵢ₊₁(x)) of Eᵢ(x), the normal terms Dᵢ₊₁ are distinct. In the recursion defining D, K₀(w,X,f) is the neutral w X f and Kₘ₊₁ is a lambda on p containing Kₘ under an inner lambda on a fresh w, up to renaming. Thus the sizes of Kₘ strictly increase, and so do those of Dₘ₊₁. Only variable arguments are used in comparing these normal terms.

For i < j use Mᵢ on the left and on the right

    (Sʲ C₀) Q (↑ʲ H₀) (Sʲ⁺¹ C₀)

where Sʲ and ↑ʲ mean j iterations of the displayed syntactic operations. This right input reduces to Mⱼ. Include all simultaneous weakenings when needed. The left input has just one redex. After developing it the rest of the call reduces to Πz:Mᵢ₊₁.e. On the right the head path passes the shifted predicate to C₀ and calls the handler on O, its shift, and the next selector. The child at the domain is the raw right input at j+1 exactly.

At stack length **two** the right path consumes just ↑ʲ H₀ and ↑ʲ⁺¹ H₀. The shifts of the selector take an argument at length three. So do the shifts of the handler. At the base selector its second input is the first marked argument. At the base handler its second input is the second marked argument and the third is consumed at length one. The left path at length two consumes Hᵢ, among other steps. Use the filter which, at length two only, forbids arguments convertible to Hᵢ. It satisfies test one by transitivity of conversion, and distinguishes the two inputs by the separation just proved. Test two now proves that the Mᵢ are pairwise inconvertible. The same argument uses any other normal product step in t with a fixed nonempty path of literal product choices ending in t, provided the handler parameters retain the stated normal forms with that step substituted.

## Fourth test. The first type field of the triples

Consider now the [actual codes of the function and type](2026-12-15-a-certificate-for-the-shifted-arguments.md#generating-the-codes). The ordinary closed assignments of probe operands can be read from the first type F₀ by repeatedly entering the codomain, the domain and the domain. We show that these **Fᵢ are pairwise inconvertible**. This will be unconditional, without assuming that an operand exists which passes the probes.

We spell out what is used of the [three-entry construction](2026-12-15-carrying-a-value-at-product-formation.md#what-the-actual-head-sees). Only the positive entry with superscript 1 is used to compute the next F. The superscript 0 entries in two operand positions provide the distinguishing labels. For an input triple a, and a raw Church pair [u,v] = λR.λk.k u v with the indicated weakening, put

    π₁ b = b * (λx.λy.x)          π₂ b = b * (λx.λy.y)
    b · a = (π₁ b) a⁰ a¹ a² .

Stars here and omitted domains can be different arbitrary expressions in scope. Projections always take two arguments. For an abstraction the positive entry is

    [λa⁰.λa¹.λa².b¹, *]

where b is the body. The shift on a selector in that entry has the form

    S₁(c) = [λp⁰.λp¹.λp².c · u, *] .

The triple u codes the shifted predicate. Similarly the shift on a handler is

    R₁(h) = [λx⁰.λx¹.λx².h · v, *]

with v coding the shifted x. In the original realization these operations act simultaneously on all three entries, the zeroth in particular using the original syntax. The code of the source product with domain t gives the output type inside the second field of a pair. It has shape

    P(b) = ΠL:e.(Πw:b.ΠB:e.Eq(e → B,f* w) → L) → L ,

where b is π₂ t¹ and f* uses the other positive entry. In this argument only the literal product path to b matters. Write c for entering a codomain, d for a domain. Its word is c d d. There are no applications or substitutions along this path.

### Right input

Take the actual first type projection at index j obtained by following the indicated path after the actual head steps, starting at index zero. Its shape is

    π₂ (((Cʲ · Δ) · Hʲ) · Cnext) .

Cʲ here is the positive selector after j shifts, Hʲ a triple of handlers after j shifts and Cnext the selector triple one shift later. Shifts are still uncontracted in the new arguments. This notation does not assert identity of ignored annotations in different occurrences. The head calculation for the original selector, handler and last operator is the [calculation for M](2026-12-15-carrying-a-value-at-product-formation.md#a-typed-input-calculation). The operator on t now takes its two data outputs from the indicated substitution. Thus on reaching P the path gives the very next right input up to weakening. In particular there is no need to evaluate the next f, the equality, or anything in the other product fields.

For a group of three inputs, starting with s operands on the spine, the pair and the first selector consume arguments at counts

    s, s−1, s, s−1 .

The first two are the result type and selector. Entering k u v puts two arguments back. The next three consumptions are at s−2, s−3, s−4 for the three entries of the supplied argument. The initial count in the right input is 17, since there are three groups of five and two final projection arguments. The groups have the following counts.

| Operation | Starting count | Three actual inputs |
| --- | --- | --- |
| Each selector shift and the base selector at the predicate | 17 | 15,14,13 |
| Base selector at the handler | 12 | **10**,9,8 |
| Each handler shift and the base handler at Ω or a shift of Ω | 17 | 15,14,13 |
| Base handler at its second input | 12 | **10**,9,8 |
| Base handler at the next selector | 7 | 5,4,3 |
| Final operator on the next call, if still present | 7 | 5,4,3 |

At the end the second projection uses counts 2,1,2,1 and returns the product. A shift consumes the first group and creates a replacement first group, keeping the rest. The base selector consumes the second group and creates two groups for its handler, retaining the group for the next selector. This explains the repeated starts at 17. In the displayed output the product P is written literally. If the final operator was already contracted under the handler, the last group in the table is absent. The check is for the specified code with direct substitution, not for any program with the same meaning.

The only arguments at count ten are the zeroth entry of Hʲ and that of its next shift. They reduce to Hⱼ and Hⱼ₊₁ of test three respectively. Only the **zeroth** copy uses that simple product operator on t, even though the other entries use the codes F′ and f′. The two marked inputs must be kept faithful to the source. The other entries cannot affect which of these operands is consumed, since all actual steps just counted are fixed by the pair and abstraction syntax. This count was independently checked.

## Fifth test. What a complete development leaves

On the left permit the following expressions at i. The leading selector and handler entries already have their shifts contracted. Use a bar on a formal such as h to denote its three successive binders. In the formulas, the first actual of the handler has to be accounted for but its values do not influence the displayed part of the body.

    C = [λp̄.[λh̄.(h¹ · a) · b, *], *]
       b⁰ = λw:U.h⁰ (D₁(w))        b¹ = R₁(h¹)
    D = [λx̄.[λȳ.[λc̄.[*, P(π₂ t)], *], *], *]
       t = ((c¹ · a′) · y) · v′    v′¹ = S₁(c¹)
    Aᵢ = π₂ (((C · r) · h) · q)
       h⁰ ≡ Hᵢ                    h¹ = D                q¹ of form C .

Here C on the last line denotes the indicated **shape**, with independent choices at ignored positions. In C, p̄ denotes the three p binders, each written separately, and similarly for the other bars. In b¹ and v′¹ use the shift shapes of the fourth test with arbitrary triples in the unused input slots u,v. These ignored slots include the entries of a, a′, r, the zeroth and last entries of q and v′, the last entries of b and h, and everything off the selected path inside P. Allow arbitrary expressions in such positions, with the actual scoping constraints still observed. Displayed bound names are literal. In particular the handler body in its displayed positions does not use x̄, and the selector body there does not use p̄. Use only the written shapes in these positions, with b⁰ as written and h⁰ satisfying the stated conversion.

**Reaching the left shape.** At zero take the original first projection. Inside the handler contract the final operator on the unevaluated call. Its argument has the required selector-headed form. Normalize the zeroth handler and the application of d to the variable in b⁰. The actual selector supplied last contains one shift. In S₁(C) contract the first projection at the pair and the next three lambdas under the predicate binders. Since p̄ is unused in the displayed part that remains, this gives the shape C again. Similarly R₁(D) reduces to another D, using the independence from x̄. On the zeroth handler the shift takes Hᵢ to a term reducing to Hᵢ₊₁ by test three. These reductions work under further shifts by compatibility. They show that the actual input at any i reduces to a left shape Aᵢ. They use no equation between independently chosen projection annotations.

**Distinguishing labels.** The head of Aᵢ includes a consumption of h⁰ at count ten by the same calculation as in the table. For i < j the filter forbidding arguments convertible to Hᵢ at count ten therefore fails on the left and passes on the right. All compared handlers are closed, so weakening the whole expression under the new product binders preserves these comparisons.

**One round on the left.** Inside C and D the displayed applications have a bound variable at their head, including those in the two shift operations and the second projection in P. There is no head redex in the displayed parts of these abstractions or in the selectors themselves. The occurrence b⁰ uses the normal D₁(w). Thus a development inside any of these pieces only changes the ignored terms. Development in h⁰ preserves its required conversion. On the outer spine the only initial redex is the pair applied to the first argument of π₁ C. The second argument and all further operands stay pending, with the indicated changes inside them.

Consequently δAᵢ can still complete the displayed computation. The selector supplies a and b to the handler. The handler returns the pair containing P with t using q¹ as selector, the shifted handler as second actual and the shifted q¹ as last actual, in their positive positions. The second projection gives the literal product. In its c d d field the zeroth handler is now convertible to Hᵢ₊₁, since the old h⁰ was convertible to Hᵢ. Contract the two positive shifts R₁(D) and S₁(q¹) in that field by the reductions just checked. This gives the required U with an Aᵢ₊₁ at that path. The arbitrary data in ignored positions can change again. Nothing requires developing the rest of the reached product any further.

Apply test two with E consisting of these left and actual right inputs for i < j, including common weakenings. We get separation, hence the stated pairwise inconvertibility of the actual Fᵢ by confluence. This argument separates even though the product words c d d can be read **indefinitely** from both types.

## Sixth test. Preserve an origin through an arbitrary argument

The last result already prevents any two probe operands at different levels from being convertible after independent ordinary closings. Indeed their closed assigned types are Fᵢ by [generation in the actual probes](2026-12-15-reading-a-product-cycle.md#sixth-test-use-on-an-actual-return-and-on-a-false-one). Ordinary subject reduction to a common term and uniqueness of types in ★ would contradict test five. But the **applications** fᵢ rᵢ all have the very same type e. Also rᵢ can run arbitrary code, including extra uses of H at the forbidden arity.

Here is a stronger invariant for comparing the applications. Fix one nonempty product word. At each depth start the head evaluation at the term obtained from the preceding first product by that word. Compare labels at the current depth only, starting afresh with no operands pending.

Allow marks on lambda binders, copied in substitution and discarded with the lambda when contracted. Add the mark of the consumed binder to the label of each head step. Two facts about this convention will be used.

* The trace to the product of a reduct is an ordered subsequence of the original one, with each retained operand replaced by a reduct and the same count and binder mark retained. This follows from the two alternatives of test one, which also put the product endpoint below the original product. Iterating on the selected fields gives the assertion separately at every depth.
* Cofinality, monotonicity and factorization hold with these marks, and every unmarked reduction from a marked input lifts. For example encode a marked domain A as Πz:s′.A, with z unused and s′ a new sort outside the original alphabet, used nowhere else. This adds no redex, and every step and complete development corresponds exactly, with weakening in A. Equivalently keep the bit as part of each lambda constructor in the parallel reduction proofs. The erasure here just forgets the bit.

Suppose a particular marked input V has an infinite sequence of product paths. Assume that at depth d the trace to the first product has just one marked consumption. This consumption is the first one of a fixed arity k, with operand convertible to some specified T(d), ignoring marks. Assume also that there are classes of marked terms A(d) with these properties.

1. V reduces to a member of A(0).
2. Every member of A(d) has a marked consumption before its first product.
3. Developing such a member once, then reducing compatibly, gives literal products with the chosen path ending at some member of A(d+1).

Then **every reduct** W of V has at all sufficiently late depths a first step of arity k with operand convertible to T(d). Here W can be given just as an unmarked reduct. First lift its reduction. Join W with the chosen member of A(0) in marked syntax. Hence W reduces to δⁿ of this member for some n by cofinality. For every d ≥ n it reduces to δᵈ of that member, and by condition 3 and monotonicity this further reduces through d literal paths to a member of A(d). To see the latter assertion move the remaining d−1 developments across the reduction in condition 3, project to the literal field and iterate.

The trace of W at depth d therefore still contains a mark. Use the subsequence assertion from W to this last reduct, whose first d path words are already literal and whose current trace contains a mark by condition 2. Now use it from V to W. The mark has just one possible source at this depth. In V no earlier step of this arity was available. This proves the first-step assertion. No uniqueness of marked steps in the arbitrary classes A(d) was assumed.

For a common reduct the two markings can be **different**. At sufficiently late d the first step at arity k in that same unmarked trace has to give both prescribed answers. A term merely convertible to V need not itself have the specified **first** such consumption. Its trace does contain some consumption of that arity with the prescribed operand up to conversion, by projecting from it to a common reduct.

## Seventh test. Actual applications cannot repeat either

Let fᵢ be the closed function projection at stage i, using the actual shifts of the two-field calculation. Take an operand r which passes the following **raw** tests indefinitely. With fresh names and all older names retained require

    r L g ⇝ g w B p            p H t ⇝ t

and repeat with w. The [ordinary implication](2026-12-15-a-certificate-for-the-shifted-arguments.md#eighth-test-a-check-on-the-operand-alone) gives exactly these paths in a putative successful closed application. The requirement is stable under arbitrary substitutions on the older names. It is also stable under compatible reduction of the operand. Indeed a finite head trace to a neutral variable with its operands projects to a trace with the same head and reducts of those operands, by test one with this terminal case. For p H t the terminal case has no operands. Repeat this projection for each finite depth. Both assertions work with marks.

Use the path c d d d at the exposed product

    e → Πk:((X → B*) → e).k (λh:X.(I(Y) h) e) .

The X in the **domain of k** is the next application. It arises at the [concrete Q](2026-12-15-a-certificate-for-the-shifted-arguments.md#the-fixed-part) in the continuation. In more detail, at a supplied w and B the continuation applies p to C, Q and I(X) with

    X = fᵢ₊₁ w
    Q = λu:(X → e → B).e → Πk:((X → B) → e).k (λh:X.(u h) e) .

The displayed next projection is the actual occurrence in that position. Only this occurrence is needed. When the fresh g in the first probe is replaced by this continuation, the second probe returns the supplied Q, leaving the identity as its argument. These statements use head steps all the way to the first product.

### The original trace

Use the table in test four with superscript 2 on the operative positive entry in place of 1. Every translation of an application at entry 2 still applies the first projection of that entry to **all three** operands. The operator now has one further argument r waiting. The starting counts in the groups are 18, 13 and 8. Mark only the binder for the **zeroth argument h⁰** in the base selector at this positive entry, in both the initial selector and the selector supplied last, underneath any shifts. Leave all other code including the original r unmarked.

At depth zero the first count **eleven** occurs at precisely that marked binder. The argument is convertible to Hᵢ. The next field comes from the copy of the selector supplied last and its shift. In particular both selector positions again carry the mark inside the new function projection. At depth d this gives the consumption with argument convertible to Hᵢ₊d as in test four.

Why is this the only marked consumption at that depth? Use the original probes with the entire suffix of preceding pairs still fresh. The operand and proof traces before supplying those pairs have no marks, since they were obtained entirely from the original unmarked r and variables. Substituting all the older continuations leaves each head step intact up to its indicated endpoint. During those steps no substituted variable supplies the head. The new g receives three operands and its continuation uses p, whose steps again replay using the fresh t. The literal G and Q binders are unmarked. The copies of selectors inside the new function projections in their arguments are never evaluated on the way to this product. This proves the assertion by induction at all depths. Closing each probe first and assuming just a separate observation at each closed operand would lose this justification.

### The developed input

Use A(d) as in test five, now with current index i+d, with the two selector marks, with active entry 2, and with a further operand that satisfies the raw repeated probes. For precision the following parts of the positive shapes are required.

* In the selector use h² in the body and the shift at b², retaining the zeroth shift at b⁰. In the handler use c² and the selector shift at v′². Keep the zeroth handler condition. Other positive entries do not control the path.
* In place of the returned P use the literal abstraction λr.r e G, with the three binders of G leading to p C Q I(X) as above. In Q keep the literal product path c d d d ending in X = (π₂ t) w, with t the selector-headed call of test five at entry 2. All display binders weaken the call as appropriate. This X is independent of the formal u. No other occurrence of the next projection is needed. In these classes allow arbitrary data in C, in the final argument supplied to p, in annotations other than the indicated fields and in the unselected parts of the output product. This last freedom concerns the computation to X alone.
* Only the two indicated selector binders have to remain marked at their prescribed positions. The new operand and ignored fields can contain arbitrary marks.

As before, normalize the two shift operations in the leading parameters and contract the final product operator under the handler. This gives condition 1 of test six. The leading selector still consumes the marked argument, giving condition 2. For condition 3 the new abstraction and its calls to r and p have variable heads in their bodies. Even under Q, t has the still bound c² at its head inside the first projection. No beta pair in the specified syntax of X is developed prematurely. Other reductions in Q or G, including in their unused data, do not affect these positions. The last operand develops to another operand with the repeated probes.

After this development, complete the projection and run those probes with e,G and the actual C,Q supplied. This gives the product with the indicated X at the path. The delivered w with e,G supplied still passes all probes. In the selected function projection, contract the same two shifts as in test five, now at entry 2. In particular the shifted selector contracts under the three predicate binders **without consuming the marked binder**. The original next selector and its shifted copy therefore carry the required marks at the next stage. This proves condition 3.

### Conclusion

For every reduct of fᵢ r, at all sufficiently late depths d along c d d d, the first consumption at arity eleven has operand convertible to Hᵢ₊d. In particular

    i ≠ j     implies     fᵢ r ≢ fⱼ s

for **any two** operands satisfying the raw repeated probes. Use test six on a common reduct and the distinct normal second annotations from test three. The applications and the probes can be open in the same older scope. The argument compares the actual projected code, not arbitrary beta expansions of head traces. The separation itself persists by transitivity of conversion.

This rules out a return along this path in a successful application. By restarting after any number of stages it also covers returns that use different ordinary closings of the old variables at different stages. The finite-period route to C023 on these applications therefore cannot work, irrespective of the existence of a uniform fixed point by some other construction.

## Eighth test. What must already occur inside the operand?

Let r:F₀ be a successful ordinary closed operand. At each fresh probe write wᵢ,Bᵢ,pᵢ for the three arguments delivered to g. Then the Bᵢ at **different** stages cannot convert after any separate substitutions for older names, even raw substitutions into a common scope. Indeed by [the open equality comparison](2026-12-15-finding-the-operand.md#fourth-test-separate-the-three-operands)

    e → Bᵢ  ≡  fᵢ₊₁ wᵢ .

Here fᵢ₊₁ denotes the occurrence in the declaration for the equality at the current stage, with the same program and j = i+1 shifts in test four. In each occurrence the substitution into the product supplies the actual entry-2 application and abstraction syntax with the two shifted selectors, the shifted handler and faithful zeroth operands. All three counts of shifts are the same as for the occurrence reached from Q at that index. These facts follow by substitution of the triples, not merely by agreement on product observations. They give exactly the same arity and zeroth-entry calculations as the calls reached from Q. Conversion and the continuing raw probes survive the substitutions. Test seven applies. It also excludes repetition of the equality proofs after ordinary closings, by uniqueness at a common reduct and projection into the first predicate application of their equality types.

**A simultaneous requirement.** For every positive integer m there is a natural number N such that for **any** n₀,…,nₘ₋₁ ≥ N the original r reduces to a term containing Hₙ₀,…,Hₙₘ₋₁ as literal subterms at disjoint positions. They can all be taken inside the respective second operands of the first m probes. The same assertion holds starting at any reduct of r, with a possibly different N. This tests occurrences in r alone. No terms from its assigned type are inserted into r.

Indeed compatible reductions under the first two binders at each stage expose these m second operands at disjoint positions, as in the fourth test of the linked note. Keep all older variables free. Fix one of them Bᵢ. By the comparison above and test six, at each sufficiently late positive depth l the trace starting at e → Bᵢ, along the word c d d d repeated l times, consumes some argument at count eleven convertible to H of index i+1+l. The first codomain choice has already entered Bᵢ. Stop just before that consumption, which is therefore under the selected fields in Bᵢ. The operand reduces to the **literal** H of that index by confluence and normality. None of these reductions instantiates a surrounding binder. Unused weakenings can simply be omitted, by reflection of reduction under renaming. This gives the assertion independently for the m indices after taking a common threshold. Starting at a reduct of r use the projected fresh probes of test seven. At each finite prefix their second operands are reducts of the respective Bᵢ, by tracing the neutral endpoints. So the comparisons still hold.

This excludes any proposed responsive r with a reduct whose further reducts omit even an unbounded subsequence of these specific normal handlers, or with a uniform bound on their disjoint multiplicity at sufficiently large indices. A restriction just on what is written initially would not suffice. Even the selector call of test three can generate Hⱼ at arbitrarily late stages. Taking a step with multiple copies of its input can also generate several copies at once. The requirement does not prove that any responsive operand exists or that every candidate must fail.

## Kernel check of tests one and two

Run this input in formal with Lean 4.33.1 and lake env lean --stdin. The report for apart listed propext and Quot.sound only. Mark records a step's arity and operand. Pass requires every step to the product to meet the given predicate. Path allows the empty word, and Test requires the two products and both directed conditions from test two. The separation proof quantifies over arbitrary sorts and arbitrary relations. The later use of a bit on the binder and the instantiations on the concrete codes are informal.

```lean
import FrontierResearch.Budget
import FrontierResearch.TwinStream
namespace FrontierResearch.ReadShift
open Tm Regular WeakHead TwinStream Delay
universe u
variable {S : Type u} {x y m n v a b c d : Tm S} {k : Nat}
inductive Mark : Nat → Tm S → Tm S → Tm S → Prop where
  | root {A a b : Tm S} : Mark 1 a (app (lam A b) a) (b.inst a)
  | left {j : Nat} {a f g b : Tm S} : Mark j a f g →
      Mark (j+1) a (app f b) (app g b)
def Remains (k : Nat) (a n v : Tm S) :=
  Red n v ∨ ∃ b w, Red a b ∧ Mark k b v w ∧ Red n w
theorem across (h : Mark k a m n) (p : Par m v) : Remains k a n v := by
  induction h generalizing v with
  | root =>
    cases p with
    | beta r t => exact .inl (r.inst t).red
    | app l t =>
      cases l with
      | lam _ r => exact .inr ⟨_, _, t.red, .root, (r.inst t).red⟩
  | left s i =>
    cases p with
    | app r t =>
      rcases i r with z | ⟨_, _, g, u, w⟩
      · exact .inl (.app z t.red)
      · exact .inr ⟨_, _, g, .left u, .app w t.red⟩
    | beta => cases s
theorem carry (h : Mark k a m n) (q : Red m v) : Remains k a n v := by
  apply q.preserve (Q := Remains k a n) _ (.inr ⟨a, n, .refl, h, .refl⟩)
  rintro _ _ (r | ⟨_, _, s, t, u⟩) p
  · exact .inl (r.trans p.red)
  · rcases across t p with z | ⟨_, _, g, l, w⟩
    · exact .inl (u.trans z)
    · exact .inr ⟨_, _, s.trans g, l, u.trans w⟩
abbrev Filter (S : Type u) := Nat → Tm S → Prop
def Closed (P : Filter S) := ∀ {i t u}, P i t → Red t u → P i u
inductive Pass (P : Filter S) : Tm S → Prop where
  | endPi {A B : Tm S} : Pass P (pi A B)
  | more {k : Nat} {a m n : Tm S} :
      Mark k a m n → P k a → Pass P n → Pass P m
theorem keep {P : Filter S} (g : Closed P) (t : Pass P m) (q : Red m v) :
    Pass P v := by
  induction t generalizing v with
  | endPi =>
    obtain ⟨_, _, rfl, _, _⟩ := q.pi_inv
    exact .endPi
  | more s b _ i =>
    rcases carry s q with z | ⟨_, _, h, l, w⟩
    · exact i z
    · exact .more l (g b h) (i w)
variable {E : Tm S → Tm S → Prop}
inductive Path (E : Tm S → Tm S → Prop) : Tm S → Tm S → Prop where
  | stop {a b : Tm S} : E a b → Path E a b
  | dom {a b c d : Tm S} : Path E a c → Path E (pi a b) (pi c d)
  | cod {a b c d : Tm S} : Path E b d → Path E (pi a b) (pi c d)
theorem through (k : Nat) (A B : Tm S) :
    advance k (pi A B) = pi (advance k A) (advance k B) := by
  induction k generalizing A B with
  | zero => rfl
  | succ _ i => rw [advance, dev, i]; rfl
theorem down (p : Path E x y) (r : Red y (advance k x)) :
    ∃ f g, E f g ∧ Red g (advance k f) := by
  induction p with
  | stop j => exact ⟨_, _, j, r⟩
  | dom _ i =>
    rw [through] at r
    obtain ⟨_, _, t, u, _⟩ := r.pi_inv
    cases t
    exact i u
  | cod _ i =>
    rw [through] at r
    obtain ⟨_, _, t, _, w⟩ := r.pi_inv
    cases t
    exact i w
def Test (E : Tm S → Tm S → Prop) :=
  ∀ {x y}, E x y →
    (∃ P, Closed P ∧ Pass P y ∧ ¬ Pass P x) ∧
    ∃ a b c d, Red (dev x) (pi a b) ∧ Head y (pi c d) ∧ Path E (pi a b) (pi c d)
theorem impossible (h : Test E) (e : E x y) (r : Red y (advance k x)) : False := by
  induction k generalizing x y with
  | zero =>
    obtain ⟨_, g, t, u⟩ := (h e).1
    exact u (keep g t r)
  | succ k i =>
    obtain ⟨_, _, _, _, w, j, p⟩ := (h e).2
    rw [advance] at r
    have d := r.trans (Budget.mapRed k w)
    rw [through] at d
    have s := j.factor d
    rw [← through] at s
    obtain ⟨_, _, e', r'⟩ := down p s
    exact i e' r'
theorem apart (h : Test E) (e : E x y) : ¬ Conv x y := by
  intro c
  obtain ⟨_, u, w⟩ := Conv.join c
  obtain ⟨_, q⟩ := Parallel.count u
  exact impossible h e (w.trans (Delay.bound q))
#print axioms apart
end FrontierResearch.ReadShift
```

## Evidence and boundary

Independent reviews checked the stack counts, retained fields under development, the two colorings at a common reduct, the role of keeping all the probes open and the simultaneous requirement. The proof records the qualifications about the zeroth operands and where uniqueness of the marked consumption is used. The repeated-type and repeated-application alternatives of [the product-cycle test](2026-12-15-reading-a-product-cycle.md#sixth-test-use-on-an-actual-return-and-on-a-false-one) are now excluded for this code. A cycle in another program remains possible. So does a responsive operand here with no period. [The paired-binder countertest](2026-12-14-head-test-limit.md) still separates the head question from the full historical one. Nothing alters [the printed rule's refutation](../research/claims/C001.md).

**Next question.** Can the shifted selector be kept from consuming its argument at a sufficiently late stage while replaying the finite ordinary proof of an operand at F₀? It would suffice to keep the product path and the assignment comparison, since the latter forces exactly those late consumptions in the second operand. The comparison must survive substitutions of actual operands even when the return depends on them, the obstruction also present in [C089](../research/claims/C089.md).
