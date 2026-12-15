# One declaration for a search for infinite typing demands

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Search](../experiments/route-a-closure/observer.py) · Informal. Historical EP remains open.

**Search reduction.** For an infinite [guarded path](route-a-spines.md#which-paths-would-refute-ep), even with the weaker guard below, it suffices to search 13 fixed four-sort tables for inputs of at most four sorts, or one six-sort table without any size bound. Only one declaration H is needed, even during the search. A positive hit still needs ordinary typing. The table reduction is specific to this certificate. The separate context argument with tags works for arbitrary EP judgments in the stated systems.

## What forces a smaller proof?

Use [ordinary D and reduction-only R](../research/problem.md). Write ↠ for compatible beta reduction. A terminal sort q has no outgoing axiom. A guard is a sort r such that for every r:p and rule (p,q,s), q is terminal. **Incoming axioms at q are allowed.** A D judgment C:q now permits a literal sort as well as a product. Lookup and [application correctness](../research/claims/C019.md#1-applications) would sort q, and a lambda needs a product type up to conversion. We therefore count only moves returning a product. For example with r:q terminal on the right, and (q,q,s), the body of λd:r.d can receive r:q. It need not lead to any product.

Start with a D-sorted product. Select a written λd:L.y a₁ … aₙ with L ↠ r and variable y, possibly n = 0. Descend only through either child of Π or λ and arguments of variable-headed applications. Keep the binder declarations. Start with y's declaration. For each argument take the first weak-head product Πx:A.B and continue with B[aᵢ/x]. Take the first weak-head product once more. This is the next state. No reductions inside a state to expose a site. Missing products give no move.

## Which tables?

Color every sort by membership in the chosen guard set (the r actually used), and in the set of all targets of axioms from that set. Used guards have outgoing axioms. Indeed each selected lambda has a sorted domain and D subject reduction gives r:p. The next product is again D-sorted by [spine readiness](route-a-spines.md#which-paths-would-refute-ep). That argument through lookup, product inversion and substitution needs no isolation of q when the next product exists.

| Sort | Neither | Guard only | Target only | Both |
| --- | --- | --- | --- | --- |
| Nonterminal | E | G | P | B |
| Terminal | Q | impossible | U | impossible |

On these six letters allow all axioms except that Q,U have none outgoing and G,B point only to P,B,U. Allow all rules except that a first input P,B,U requires second input Q,U. Keep the indicated constraints when restricting to a subset.

Coloring preserves every axiom and rule, so maps D derivations. It preserves the exact head steps, stopping positions, substitutions and selected addresses. The image guards still pass the negative test because the only allowed second inputs there are terminal. A nonempty run uses a guard, an axiom target and a terminal sort, possibly sharing roles. With at most four letters, extend the palette to any four containing them. Exactly 13 subsets of size four meet those three needs. Exhaustive testing finds no guard-preserving axiom and rule map from one of the 13 to another, or from the full table to any of them. This only concerns uniform sort maps preserving the designated guards. Every four-letter table embeds into the full one. Arbitrary failures of EP need not survive adding rules.

## How to keep a single variable

In each of these tables choose a:w so C = a→a has a sort j unrestricted as first rule input. Take a = E if available, else P if available, else B. Use w = E in the first case. For P use a terminal letter, and for B use U in the remaining palette GBQU. Each time (w,w,j) is allowed for every unrestricted j, of which there is at least one. Use unused binders for arrows. Put

    t = λx:a.x                  H : ΠF:(C→a). F t
    D₀ = H (λ_:C.C)             Dᵢ₊₁ = H (λ_:C.C→C) Dᵢ
    boxᵢ(A) = H (λ_:C.C→A) Dᵢ .

In these tables C has every sort. The H declaration is R-valid by t:C and (j,s,j) for every s. Each Dᵢ has R type C. For any A:s, C→A has sort a by (j,s,a), so the displayed operation has type C→a. H gives it the assignment (λ_:C.C→A) t, reducing to C→A. Applying to Dᵢ returns **exactly A**, both by the raw procedure before final exposure and by typing in the same system D or R. The same calculation gives the Dᵢ typings. All terms inserted around A are normal with unused binders. Using t itself as the last argument instead creates a search bug. Opening its x introduces the same t again.

Replace context variables from oldest to newest by boxes of their already translated types. At a Π or λ, search the domain as written and open the body by substituting box₀(domain) before searching it, including at d. At each scan only H is free. The domain does not bind its own variable, and all outer binders have already been opened. The script checks scope on entry. Even sites inside inserted arguments can be used. We need no converse mapping of these paths back to the source. This scan is finite by structural recursion with a finite environment. Each variable image is already built. In a box, C contains no lambda, and the new lambdas all have a product annotation C, so none is a guard. D₀ has no site and the same holds for Dᵢ₊₁ by induction. All these new binders are unused. Thus scanning the box gives exactly the moves of its stored domain, even for a nonzero tag.

Every original run is simulated. Variable heads stay neutral and their old arguments are still accessible. Applying the extra two arguments of the head box leaves exactly the translated declaration. Head steps to products commute with substitution, and extending the retained environment agrees with opening. Thus the same next product is obtained with the retained substitution. D typing of the starting product is preserved by substitution. The process can acquire additional moves.

## Why additional moves are safe

Let length count the supremum of numbers of moves. Allow the initial scan on any written term without first exposing it. All later states are first products as above. Two facts concern raw syntax.

* A finite path persists under reduction. Π, λ and H spines reduce componentwise. An opened body reduces to the new opened body since the box construction respects reduction. At a guard use confluence for L. At each argument use [first-product projection](../research/claims/C038.md#1-the-descent-test) and substitution. The new first product exists by confluence and head standardization and is a reduct of the old one. Repeat for the rest of the path.
* A path also persists when arbitrary **literal nonguard sort leaves** are replaced by any well-scoped terms at those positions, and guard leaves by guard leaves. Variables and every other node are kept. As the two products are scoped in H and all retained binders agree in position, replacements may refer to precisely the variables in scope there. A chosen head contraction still contracts the same lambda, and the relation survives instantiation, including copied or erased replacements. A head sequence ending at a product or a guard therefore still ends there up to these replacements. Box insertion preserves the relation too. Thus a nonempty path from p to such an instance of p gives unbounded lengths by replay. Reversing this comparison is unsound.

**Bound.** For any R derivation Δ ⊢ m:T, replace the variables by H spines of finite length whose raw computed assignments before final exposure are exactly their translated declarations. Then m after replacement has finite length. Neither typing nor injectivity of this substitution is needed. Take H itself unchanged for the initial context.

Induct on the derivation, pushing weakening to lookup and axiom leaves. Variables use the hypothesis and sorts have no moves. The bound concerns the subject, not its assignment. In an application all scanned sites already occur in its two children. A return type is followed only at a lambda root, where formation will supply a separate proof for it. For either binder first bound its domain A after substitution. Extend by the box of that domain, which has exactly the same length. Use the body induction hypothesis. This pays for sites inside inserted boxes, even if their stored types have no relation to the return of the enclosing call.

Only a move at a lambda root remains. A translated annotation reaching r already reached r before replacement, since neutral substitutions cannot unblock a head computation. The untranslated body was a variable spine, since no head contraction is allowed to expose H there. Invert introduction and product formation. There is a smaller proof sorting the body's assigned type W at a terminal q, using r:p by ordinary subject reduction. The computed return reduces to the translated W. Indeed at lookup start with the given exact assignment, at each application project to the product used in the proof, then substitute the argument. Include every intervening assignment reduction. As the return exposes a product, W cannot be a literal sort by confluence. It is a product. Its translation is below the next first product by projection. By persistence that product's length is bounded by the induction hypothesis for W in the extended substitution. This proves the bound.

Thus unbounded lengths at a D-sorted product exclude **every** R typing, even of any reduct. Both historical endings at its literal sort fail. One may close the product by binding H, since its declaration has an unrestricted sort and R inversion would have to sort the body.

## Tags preserve the original typing question

The scan above uses tag zero throughout. A **different** question is whether an R proof can be read back in the original context. Without tags even X:a, Y:a, g:X, k:Y→a would let k g type after identifying X and Y. Give each declaration a distinct index. In any R-valid context Δ, an ordinary judgment has historical EP exactly when its translation into the single H context does. This part only needs a:w, (w,w,b) and (j,s,b) for all s and b in {j,a}. It applies also to ★ and Ω⁺ with a = w = j = e. Forward use exact R substitution.

For reflection, allow each box payload to be any reduct of its original translated declaration. Treat these boxes as atoms decoding to their own variables. H is fresh. A spine headed by H parses uniquely at its first two arguments by the distinct normal tags. Terms built from the atoms, local variables, sorts and constructors are closed under reduction. Each atom has only internal payload steps and never becomes a lambda. Payloads have no free variable other than H. Hence decoding commutes with local substitution and maps reduction to reduction or equality. Formally establish this first for boxes of the oldest declaration and then successively for each larger prefix.

In a valid decoded local extension, induct on R proofs for subjects of this grammar. The assignment belongs to the grammar too and the decoded judgment holds. At an entire box, skip its internal proof. Spine inversion gives only reducts of its payload, so decode by lookup and assignment reduction in Δ. Else use the constructor rule. For a binder decode the domain sorting first to justify extension. For introduction decode the body assignment before the product sorting. For application use the substitution property, and for final reduction use closure. This covers assignments generated inside the proof. Decode both premises and the target reduction of a last expansion if present. This preserves the original table. The R-valid context restriction costs nothing for finding a failure. If a D-valid context is not R-valid, the first declaration that cannot be added has a D sorting in an R-valid prefix and no R sorting there. That is already a failure at a literal sort.

## Search and controls

Run `python3.12 -B experiments/route-a-closure/observer.py` with Python 3.12.5. Deterministic. Use 96 head iterations, 96,000 nodes and depth eight in the recursive search. A limit gives UNKNOWN. Compare head results and substitutions with [a separate reducer](../experiments/pair-witness/probe.py) and finite R typings with full reduction closures. No negative R result is used as evidence against D.

Write M(V) = Πk:((r→V)→a). k (λd:r.H (λf:C.f V)). Across 20 table and guard choices, 140 finite typings passed. Another 40 tests bound the returning head locally. Both Πg:(type of H).M(C) with g in place of H and Πg:C.Πk:((r→C)→a).k (λd:r.g) give exactly the successor C. In 18 choices C matches M(C) in the wrong direction, yet M(C) moves once to C and stops. The tag trap fired on all 14 tables. In the six-letter table, all 3,160 subjects of sizes 1, 3 or 5 over E and the four declarations in that example agreed on R typability and literal sorts before and after tagging. Exactly 293 had a type. With F = λx:a.λw:a.M(x x (C→w)), the successive first products from F F s grow by replacing a nonguard seed s with C→s. Using w alone gives exact cycles. All 40 raw hits fail D because x:a cannot apply to itself.

### Recursion in every table

Five palettes lack E. At a = P or B, the usual [C018](../research/claims/C018.md#why-the-initial-type-is-legal) construction would need a rule with first two inputs a,a to form σ x p → p x. Insert a dummy argument in the result. Here P in the linked formulas means the power operation. Use a for ★, result C and Δ = λx:U. E x → C. Change exactly

    J p = Πx:U. σ x p → C → p x       E x = Πp:P U. σ x p → C → p (d x)
    c₀  = λp:P U. λh:J p. λ_:C. h Ω h⁺ t
    h₀  = λx:U. λy:σ x Δ. λ_:C. λc:E x. F (c Δ y t (S c))
    Tᵢ  = cᵢ Δ hᵢ t (S cᵢ).

Now C → p x can use a terminal result sort. The two head computations become cᵢ p h t ↠ h Ω h⁺ t and hᵢ x y t c ↠ F (c Δ y t (S c)), by the same induction. Thus Tᵢ reaches F Tᵢ₊₁. Check T₀:C with F:C→C a variable in each table. Check the supplied F at that exact normal type, then substitute in R. The script compares substitution with direct construction and checks the first two shifts per table with F = λX:C.λw:a.C → X w. Each table has a:a.

For each of 20 table and guard choices start W at X (C→w). Apply a word of length one to three, inside out, using f W, C→W, W→a or M(W). Let V omit the f operations. In F = λX:C.λw:a.M(V) replace the outer call by H (λf:C.W). The computed return reduces to V by replacing the outer f by the identity.

For each choice, 32 of 84 handlers contain a written Π_:r.(b c). This is a separate syntax check. D generation at that product would force b c to have a terminal sort, impossible even with conversion by application correctness. The other 52 have exact R typings.

From the first products of T₀ a, maximum lengths 1, 2, 3 occurred in 720, 280, 40 of the 1,040 typed trials. These share 312 distinct typed inputs after identifying identical syntax with identical H. No limits were hit in this run.

**Why longer words of the same grammar cannot help.** After applying T₀, X becomes T₁, an application with a head redex. The scan cannot enter the base X (C→w). In a D-typed open handler, every M argument and V must be a written product by the preceding domain test. At the outer move, exposing W[t/f] strips any initial calls to t and stops at the first product, before the base. Inside an ordinary M the move returns its product argument directly after the identity call. Hence each move drops at least one level of nested markers. To see that opening cannot increase this count, the extra binders in arrows are unused, the images of f have no markers, and opening k only copies its domain, with strictly fewer nested markers. The only possible extra lambda of domain a is t itself, whose body after opening returns a literal. Thus even with inserted calls the bound is one plus the number of M letters.

**Open.** Can a typed operation expose its recursive call on this path indefinitely? This search requires a product before a marker can be installed. It leaves open programs whose return computes a product in a different way.
