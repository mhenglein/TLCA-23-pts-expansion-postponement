# When copying can force another typing request

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Replay](../experiments/route-a-closure/delivery.py) · Informal argument for review. [Historical EP](../research/problem.md) remains open.

**Search criterion.** A failure would force an infinite descent through saved types. Infinitely often a contraction must copy an argument containing a λ and some whole copy must later serve as a function. This gives a sufficient test on ordinary conversions in **any** PTS. For the [two-call candidate](route-a-retention.md) there is also a test on the declarations supplying entire calls, even when their head products disagree.

## Three ways to break a simpler test

Use ★:★ and (★,★,★). Write I = ★→★, F = λz:★.z→★ and H = λf:I.f (f ★).

1. In (λx:I→I.H (x F)) (λf:I.f), reduce H under x first. The argument looks neutral. After substitution the two copies of F give nested products with the same origin.
2. In (λa:I→★.(λf:I.a f) F) H the inner binder uses f once. Substitute H and reduce under f. Now it uses f twice.
3. Save the actual body assignment B of each λ as another child under that binder, as in [C017](../research/claims/C017.md#saving-one-result-type). In (λf:I.λa:★.a) (λz:★.(λw:★.z) ★), choose B = (λ_:★.★) (f (f ★)) for the inner introduction. Conversion licenses a:B. The written inner λ ignores f. Its saved child uses f twice. Substitute and contract the outer call of the supplied function inside B. Both copies of λw now lie on one path.

All three ordinary subjects admit R typings. These are counterexamples to shortcuts in the argument.

## Separation of copies

Consider one finite or infinite reduction. For saved syntax use λx:A.(b | B), with x bound in b and B. At a root β step drop B and substitute into b, including all its saved fields. Allow steps in any child. Mark each initial λ distinctly. Copies inherit marks. The same argument works marking any one constructor, including products.

Put brackets around a whole inserted argument. Copy, move, substitute into and erase brackets with the enclosed term. A step inside [u] leaves [u′], even at its root or in a saved child. A bracket is **used as a function** if [λx:A.(b | B)] v contracts across the boundary. This is the only step that can remove the bracket while keeping part of its contents. Count such use after **any** number of steps and further copies along this trace. An internal application with both operands inside the brackets keeps that boundary intact.

Suppose every contraction duplicating an argument containing a mark satisfies at least one condition.

* Each pair of inserted copies is in different children of some common Π.
* No inserted copy will be used as a function.

Then no path from root to leaf ever repeats a mark. For each equal pair maintain either a separating Π as above, or disjoint regions containing the pair, neither to be used as a function, with all their free names global or bound **above both**. Use fresh bound names throughout.

* For two occurrences in different copies of the current argument start again with the stated separation. The argument's free names came from outside the redex. For two in one copy transport the old separation inside that copy, or keep any enclosing separation.
* A separating product survives with both children in place if both occurrences survive, except for the cross-copy case just handled. A region stays whole through an internal step and acquires no new free names. A contraction crossing its boundary can take it along, substitute into it or drop it. Peeling its root λ off from outside is excluded.
* A contracted binder scoping over only one of the two brackets cannot occur free there. Thus an argument containing one member of a pair cannot be inserted inside its mate's bracket in the body. When both brackets are under that binder, new free names from its argument are still bound above both or global. At a new split use the two new brackets, including when one copy is in a saved field.

Thus branch length counted in marks is bounded by the initial number of marks. For an infinite trace of unbounded marked depth, infinitely many steps must violate both conditions. Otherwise relabel distinctly just after the last violation and use the bound on the tail.

## A test on the conversions of an ordinary derivation

Let J allow compatible β contractions (λx:A.b) a → b[a/x] when at least one test passes on the **plain** redex.

1. No instance of a can reduce to a λ.
2. No instance of A can reduce to a Π.
3. b uses only Π, sorts, x and names bound within b.

Instances allow arbitrary simultaneous capture-free substitution for free names, including those bound outside the redex. Reduction includes zero steps. For example a with a weak-head product passes test 1. A literal sort A passes test 2. Identity at any A passes test 3.

**Claim.** Let Dⱼ be ordinary D using the equivalence closure of J for every conversion, including in context and type formation. Then every Dⱼ judgment has historical EP with the original R rules. No assumption on normalization, Ax or Ru is needed.

**Lifting.** Each root test persists under substitution and reduction of components, keeping x bound. For tests 1 and 2 compose substitutions and lift the earlier reductions through them. For test 3 the body is closed except for x and contains no redex. Thus parallel J has the diamond property. Use component diamonds on a retained redex. When one side contracts and the other retains, contract the retained redex to the substituted common components. On the contracted side use parallel substitution, proved by induction with the same stability. If both contract, use substitution on both. This gives confluence and product injectivity by projecting a join.

Use [ordinary subject reduction](../research/claims/C004.md) and [decorated lifting](../research/claims/C017.md#following-ordinary-reductions) with this relation. Here are the dependencies of the adaptation.

* Ordinary weakening, typed substitution and correctness of types use substitution stability and the unchanged formation rules. Decorate by inverting the product premise of each introduction to get A:p, b:B and B:q with the same rule (p,q,u). Final conversions keep the decoration. Substitute decorated images at the exact declared types, lifting through binders. At converted variables reapply the conversions. A reduced declaration admits the identity substitution back by conversion to the old sorted declaration.
* Lift one **visible** J step, leaving saved children untouched except for copying, erasing and substitution. At a root application the introduced Πx:A.B and expected Πx:X.Y are J-convertible. Join and project. Convert the argument to A, substitute its decoration in the body, then convert to the sorted Y[a/x] obtained by product correctness and substitution. Under a changed domain transport both the body and the saved typing to the new context. Restore the old sorted assignment by conversion for a changed introduction domain or application argument. These inductions give the same Dⱼ assignment with exactly the new decoration. No subject reduction in R is used.

**Descent.** In an R-valid context seek C with T ↠ⱼ C and Γ ⊢R m:C for a decorated Γ ⊢Dⱼ m:T. If this fails, strip final conversions by joining with the new target. Lookup and sorts already work. Products need the two original sort premises, in order. Applications use the two returned assignments. Join just the function domain and argument assignment and reduce both to that join. Substituting the unchanged argument preserves the codomain path. Thus a failure here descends to an immediate child.

For λ, first recover A:p, then b:C with B ↠ⱼ C. Either failure descends directly. Otherwise lift this exact path on the **saved** B:q. If C:q works in R, form Πx:A.C by the very same rule and introduce. So failure forces a failed sorting of C at q. This is a descent to a proper child followed by a finite reduction inside it.

Iterate on failures. Keep every skipped ancestor in place, lifting the chosen reductions into the original decorated tree. Only the current focus needs a typing. Each saved-child visit leaves a further λ on a single nested path. Infinitely many visits are necessary since all other moves strictly descend a finite tree.

Test 3 separates all copies by products, with no λ in b to hide another use. Test 1 prevents use as a function, since every whole residual erases to a reduct of an instance of a. Under test 2 retain an auxiliary **ordinary** typing of each whole copy at the corresponding instance of A. Initially this is the converted argument typing. Transport it by weakening, ordinary subject reduction inside the copy, context conversion when declarations change, and the actual typed substitutions at enclosing redexes. A step wholly inside a saved field leaves the owner's plain syntax unchanged. When descent enters a saved field, use its own typing. A region strictly above the focus can never again be consumed from outside. A λ at a surviving root would have a type convertible to a product by generation, forcing the instance of A to reach a product. This contradicts test 2.

Separation now bounds the nested path. Recover R validity oldest declaration first by the same result at sorts. A literal target T is unchanged. Otherwise Dⱼ correctness supplies T:s and applying the result there gives R sorting of T, enabling the historical final expansion.

**Unrestricted consequence.** Use all β in the lifting and descent instead. If EP fails, some declaration sorting, the subject request or the target sorting must fail the stronger conclusion. Its trace therefore has infinitely many copying steps violating both separation conditions with λ marks. This is a necessary condition only. The test cannot simply replace all ordinary conversions. For instance u:H F ⊢ u:(★→★)→★ holds by ordinary conversion and even by R. But H F and (★→★)→★ are distinct J-normal forms. The only β redex in H F has a λ argument, a Π domain and an application body. Lookup and confluence therefore exclude this judgment in Dⱼ.

## Whole arguments in the two-call search

For the [two-call attack](route-a-retention.md#what-would-settle-the-problem), a typed infinite run would refute EP. After the [single finite edit and grounding](route-a-retention.md#eliminate-a-class-of-programs-before-searching), erase λ domains and keep only the domain of each product, writing D(t) for that unary constructor. This erasure commutes with substitution and maps β steps to zero or one step. No typing is assumed after editing. Using the same names for images, the previous argument gives

    Nᵢ ⇝ D(Aᵢ)      Aᵢ = D(Zᵢ) ≡ Nᵢ₊₁      Zᵢ ≡ Nᵢ₊₂.

Here ⇝ follows the head, stopping on reaching the requested term without going under a product. Start with any finite common reduct Pᵢ of Aᵢ and Nᵢ₊₁. It is D(Xᵢ), where Zᵢ and Aᵢ₊₁ reduce to Xᵢ by [first-product projection](../research/claims/C038.md#1-the-descent-test). Thus Xᵢ is D-rooted. Expose the first D of Zᵢ, say Rᵢ. Then Rᵢ ↠ Xᵢ. Choose any comparison Rᵢ ↠ Kᵢ ↞ Nᵢ₊₂. At a visit supplied as p U the old argument gives Zᵢ ⇝ Nᵢ₊₂ along the head path, so take Kᵢ = Rᵢ. Only supply of the **whole call** via a variable can require a nonempty left leg.

Commute the left leg past Rᵢ ↠ Xᵢ to get Xᵢ ↠ Pᵢ₊₁ ↞ Kᵢ. Thus Pᵢ₊₁ joins Aᵢ₊₁ and Nᵢ₊₂. Iteration gives one reduction P₀ ↠ Dᵏ(Pₖ) for every prefix. Mark D nodes. Infinitely many steps on this trace must copy a D-containing argument with some copy later used as a function.

**Exclusion.** No infinite run has a tail admitting comparisons where each left-leg contraction satisfies any of the following, even if the right legs are arbitrary.

* Its argument can never reach a λ.
* Its argument remains D-free.
* Its binder has at most one use in the body.

Require the chosen property after **all** external substitutions and β reductions of the relevant component, fixing the contracted variable in the body test. To justify the commutation, use the parallel diamond above with restricted steps on one axis and full β on the other. A restricted root retained on the opposite side remains allowed by stability. If both contract, parallel substitution transports just the component steps. Tile the two finite paths, then serialize restricted steps from inside out. Thus Xᵢ ↠ Pᵢ₊₁ uses only allowed steps whenever the left leg does. Separation bounds the number of visits on such a tail by the D count of its starting join. This covers genuine duplication after a head mismatch.

## Falsification and limits

Run `python3.12 -B experiments/route-a-closure/delivery.py` with Python 3.12.5. Deterministic checks from the script on top of `5769d351`.

* In all 4,096 two-sort tables compare the batch and literal EP checks for u:A ⊢ u:B, u:A ⊢ λv:0.u : 0→B and their A/B reversals. Here A = (λf:0→0.f) (λx:0.x) 1 and B = (λx:0.(λy:0.x) x) 1. Both reach 1. Neither reaches the other. With 0:0, 1:0 and (0,0,0), both have sort 0 and their paths pass the J tests. All 512 such tables work. Across all tables the four positive counts are 1,186, 1,076, 1,186 and 1,076. Every positive needs the last expansion. No disagreement or timeout. A negative without D proves nothing about EP.
* Start from all 235,022 closed erased terms containing D through 10 nodes over one constant. Compare 112,042 outgoing edges with independent β code, following steps without D duplication or with a visibly rigid argument. Check 238,910 states. Of the duplications, follow 811 and exclude 241. For decorated syntax through 11 nodes with at least two λs plus 16 controls, check 187,535 states and 16,959 admitted steps, including 53 copying λs. Check substitution and erasure separately. Skip 89 steps outside the tested conditions. These raw checks do not use test 2.
* For the two-call inputs, delay the supplied declaration's product body, optionally replacing its domain U by (λp:★.(λ_:★.p) p) U. All 30 nonempty binary choices through length four admit R typing at ★ for the wrapped input. All 98 visits miss the old head comparison. 49 duplicate a product harmlessly. From the script directory run `python3.12 -B -c 'from delivery import examples; examples(5)'` for 62 inputs, 258 mismatches and 129 such duplications.

Limits are 500,000 states per enumeration, 96 head iterations, 24,000 nodes per bounded term, 5,000 terms per literal closure and 10 candidates / 60,000 queries per whole input. A first run sharing the query budget reached it at length five. Resetting the cache per input resolved that UNKNOWN. Finite checks cannot rule out an infinite run. Can a typed program keep delivering a function that duplicates the next product **and** forces another failed sorting?
