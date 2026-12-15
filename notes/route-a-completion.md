# A single identity test and a permanent false positive

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Search](../experiments/route-a-closure/completion.py) · Informal. [Historical EP](../research/problem.md) remains open.

**The missing pair can be indispensable in every completed proof at every depth.** In the four-sort example below it also blocks ordinary typing. To avoid that false positive we can search for the loss of a literal sort when erasing **one identity at a lambda body**. The unrestricted test covers the full problem. The finite search recovered all 404,106 typed inputs.

## Certify the ordinary side first

Write H(B) = Πx:A.B and I(B,b) = (λz:B.z) b. In a table with a rule on every diagonal (s,s), an R-sorted B admits the identity at B → B. The result sort of that rule is immaterial. From b:E with E ≡ B in [R](../research/problem.md), reduce E and the **domain alone** of B → B to a common reduct. Application gives I(B,b):B. No sorting of the common reduct is used.

In such a table and an R-valid context, D m:q at a literal sort holds iff one can insert at most one I around each original lambda body in m and get R at q. Include original annotations. Each inserted B can be arbitrary well-scoped syntax. Erasing the calls restores m, so one direction is ordinary subject reduction.

For the converse induct on **arbitrary** D judgments m:T. In any R-valid context on the same variables with pointwise convertible declarations, build an expanded m′ of the indicated form with R assignment convertible to T. Only m′ needs to type. At a literal target reduce the assignment to that literal by confluence. Lookup uses the current declaration. Use weakening on the matching prefix. At a product use the expanded domain to extend the context, then the expanded codomain and the same rule. At application expose the inferred product by confluence, join its domain with the argument assignment and apply. The expanded argument reduces to the original, so substitution gives convertible results. Conversion changes nothing.

At a lambda apply induction to the product formation premise, obtaining Πx:A′.B′ sorted in R. Its outer product remains literal. By inversion the extension by A′ is valid and B′ is sorted there. Apply the body induction with that extension as the **R context**. The input D derivation is still under x:A. Its expanded b′ has an assignment convertible to B′. Use I(B′,b′) if assignment reduction alone does not reach B′. Abstract at the very product already obtained. This uses neither R context conversion nor the desired inference on the unexpanded body.

Thus in this table EP is equivalent to preserving R sorts under a single λx:A.I(B,b) ↦ λx:A.b anywhere in a subject. Erase outer insertions before inner ones, discarding their added annotations. Exact sorting then follows for every D sorting in an R-valid context. This gives [cofinal sorting](2026-12-14-cofinal-sort.md) by ordinary subject reduction. Conversely, given R m′:q and one erasure m′ → m, ordinary soundness and subject reduction give D m:q. Apply EP to **m itself**. The subject is fixed and the literal q cannot contract, so either ending gives R m:q.

## A fixed position suffices for universal EP

If universal EP fails, take a failing [finite table with terminal mismatches](route-a-colours.md). For a two-sort source one can take the [single-gap table](route-a-holes.md) of at most 25 sorts. Both constructions support all diagonals. Use their existing marker g:G (called h:H in the first construction) and default j. For every p, (p,G) has an output r with (r,G) giving j, and (p,j) gives j. Indeed r is a fresh label, an intermediate, blue or j, never an old input to the marker.

Use [C002](../research/claims/C002.md) in this failing table. It gives Γ ⊢R H(B):p and Γ,x:A ⊢R b:C with B ↠ C but for **every** H(B) ↠ K we lack Γ ⊢R λx:A.b:K. Otherwise inversion of the lambda gives a sorted H(E) reducing to K with b:E in R. Product injectivity makes E ≡ B, contradicting the chosen failure of C002. Bind Γ in declaration order and take fresh k.

    ΠΓ. Πk:(H(B) → g). k (λx:A.I(B,b))     →     ΠΓ. Πk:(H(B) → g). k (λx:A.b)

The left product has R sort j. Use the identity above, then k, then the marker rules. The right has **no R assignment**. Inversion would require the lambda at a reduct of H(B) by lookup of k. [Drop k](../formal/FrontierResearch/Thin.lean#L118-L132) from that typing. Conversely any such failure disproves EP by ordinary subject reduction at j. This concerns the exact right subject, with no claim about its further reducts. Neither ★ EP nor Six is assumed.

## What filling the holes preserves

Complete P to P⁺ by adding a fresh sort ⊥ with no axioms. Give missing pairs and all pairs involving ⊥ the sole result ⊥. In a fixed P-valid ordinary context, let D⁺(T) mean the set of literal sorts in D attained on **some** reduct of T. Confluence and ordinary subject reduction make this invariant under conversion.

**If D⁺ in P is nonempty, it equals the old part of D⁺ in P⁺.** In a P-R-valid context this also equals the old sorts of P⁺-R typings on terms **convertible** to T, by identity insertion in P⁺. This does not locate an R proof below T.

For the inclusion back into P, join the two typed subjects. Compare ordinary assignments on the common term by induction on syntax as in the [two-table argument](route-a-forced.md#a-candidate-and-its-falsifier). Either they convert or the subject reduces to a lambda prefix with both assignments convertible to products over that prefix ending in distinct literals p,q. Retain the P domain sortings and, if q is old, a P typing at q of some reduct of the body under the prefix.

Lookup agrees. At a literal an old right output uses an old axiom. At a product an old output requires an old rule and two old inputs. Apply induction to each child at the two actual input sorts. Equal inputs use the left proof. Unequal literals leave no lambda prefix. Reduce both children, transporting the body from the original binder to the reduced domain by ordinary P context conversion. At a lambda prepend its binder in the unequal case. At an application convertible function assignments give convertible instances. Otherwise the prefix is nonempty. If the prefix starts at x:A, the subject f reduces to λx:A.v. Each assigned function domain converts to A by product injectivity. The P sorting of A converts the left typing of the common argument a to a:A. Reduce f a to v[a/x]. Substitute a in the stored P domain sortings, the stored body reduction and, for old q, its P typing. The remaining products describe the two instance types because substitution preserves conversion. No induction on a larger contractum is needed. At the literal goal the prefix is empty.

Exact restoration fails. In the table below put L = 1 → 1. The term (λ_:L.0) (λv:1.v) has R sort 0. P⁺ also gives 1. In P even D at 1 would need L of sort 2 paired with the sole sort 3 of 1, by generation and ordinary subject reduction on the codomain. Contracting gives 0 with both sorts. The script also checks a changing assigned domain in table 359 and a normal product that gains an old sort if ⊥ can feed back into old outputs.

## One forbidden pair persists forever

Use 0:0, 0:1, 1:3. Products are symmetric. Omit {2,3}, give {0,3} and {3,3} output 2, give {1,1} output 1, and give every other pair output 0. Put

    U(T) = 1 → T       h : ΠT:0.U(T)       M(T) = λx:1.h T .

For R T:0, h T has assignment U(T) and every R assignment is a reduct of it. An R typing of M(T) exists iff some reduct of T has R sort 1. Invert the surviving lambda. Forming 1 → U(Y) forces Y:1 by the table, and that suffices by assignment reduction. Drop unused binders for closed T. Likewise a D typing forces a reduct of T at D sort 1 by joining the chosen body assignment with U(T) and preserving its sorting. This necessity works also for reducts of T with only D sort 0.

Take [C018](../research/claims/C018.md) with operator X ↦ X → X. By [open-body replacement](2026-12-14-loop-body.md#statement) its Wᵢ have R sort 0 and weak-head reduce to Wᵢ₊₁ → Wᵢ₊₁. They have no normal form. **Even in P⁺ no reduct has any D sort other than 0.** In the same context compare any proposed second sort with the ordinary 0 typing by weakening and subject reduction. The [finite comparison tree](route-a-escape.md#a-finite-test-on-a-proof) for any unequal pair must expose a product by confluence. Both children are reducts of the next stage by [first-product factorization](../research/claims/C038.md). P⁺ has a single result per input pair, so different outputs require different inputs at some child. Follow its strictly smaller comparison tree. No finite tree works.

So every P⁺-R proof anywhere below M(W₀) uses the missing pair at that lambda. The assignment before introduction is U(Y) for Y below W₀, forced to use (3,0) giving 2. Such proofs occur below every reduct by [cofinal recovery](2026-12-14-loop-body.md) of the copy operator at 0. Yet in P **no reduct even has an ordinary type**. A permanent obstruction alone is insufficient.

## Arbitrarily long successful repairs

Add q:0 → 1. Put E = I(0,0), R₀ = E, Rₙ₊₁ = Rₙ → Rₙ and let Sₙ replace every E in Rₙ by 0. Take

    T = Rₙ → q W₀       Y = Sₙ → q W₀      B = I(0,U(Y))       k : (1 → B) → 0 .

Here T:0, Y:1 and B:0 in R. The term k (λx:1.I(B,h T)) has R sort 0. Even after deleting the identity around h T it retains sort 0. Reduce the assignment U(T) to U(Y), introduce the lambda and reduce the domain of k to match. Conversely **every** successful introduction of λx:1.h T in P needs all 2ⁿ displayed E contractions in the assignment. Sort 1 of a product forces two inputs at 1, and an uncontracted E has only 0. Reductions inside W₀ cannot help. This counts sequential contractions on an explicit tree, not parallel rounds. In P⁺ the lambda can be introduced immediately at 1 → U(T) using the added rule.

## Replay and limits

Run `python3.12 -B experiments/route-a-closure/completion.py` with Python 3.12.5. Use the [batch checker](../experiments/route-a-closure/checker.py) with 24 candidate assignments per lambda and 60,000 queries. The [literal checker](../experiments/route-a-closure/audit.py) independently checks 280 finite sources and the 77 typed targets there, with full closures capped at 5,000. In the separate stress test depth 0 through 5, cap 8 left five answers unknown. Directed paths verified all six repairs, up to 32 steps. Four loop stages were checked directly. The unbounded arguments above are informal.

For the scan take seven pairs L,V with explicit paths to a common reduct, including under a binder x:a. Start from a finite identity call or one opening of the left, right and copying C018 operators. Vary a,d over all sorts. Use either h:ΠT:d.T with b=h L and B=V or h:ΠT:d.0 → U(T) with b=h L 0 and B=U(V). Check the open application at k:(Πx:a.B) → 0. On tables supporting every diagonal its source types exactly when the context is valid, L:d under x:a and, for the extra argument, 0:0. This follows by inversion of h and by identity insertion at B. Each recovery explicitly forms the product at a reduct of the inferred assignment along the L path, then joins with k's domain. Failing to find one there would be inconclusive.

Of all 4,096 two-sort tables, 2,304 support the diagonals, including 768 with 0:0 and 000 for the loops. The [cyclic samples](../experiments/route-a-closure/hunt.py) (1,024 per size, seeds 230139 and 230140) retained 795 and 834 respectively. Also run the loops on 256 symmetric four-sort tables varying eight entries around the terminal gap. These small systems need not satisfy every output restriction of the translation.

**1,578,024 trials, 404,106 typed sources, 1,420 requiring a change from the raw assignment.** Every typed source recovered, including 8,032 in the last family. Counts include overlapping trials.

Separately test every single step on both paths inside the closed product Πx:a.B, before filtering tables. An R sort at the source gives D at that exact sort at the destination, so a certified loss there alone would answer TLCA 23. Across 3,006 edges (deduplicated within runs), all 5,686,889 witnessed edge, table and sort combinations kept their exact sort. After a cutoff, every syntax child still needs some R typing, and product inputs must yield the proposed output. Intersect these necessary conditions recursively. For 159 possible source sorts the checker could not decide the premise. All 159 destinations had the requested R sort independently. Increasing the cap from 24 to 128 on those two- and three-sort loop runs left the same 159 cases. Cap 1 did not settle even the two-sort argument check.

**Next test.** Can a dependent declaration change the sorts available after substitution so that the product fails at the join? A certified loss on that side avoids having to exclude every off-path assignment for the consuming lambda.
