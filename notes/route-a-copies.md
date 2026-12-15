# One path that every later proof must follow

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Search](../experiments/route-a-closure/copies.py) · Informal. Historical EP open.

**Test.** In the same context take U with an R proof at p and an ordinary proof at q ≠ p. Label each subject product by its own two formation inputs in each proof. When a contraction copies a product it copies its labels. Follow a finite path through product domains and bodies to a chosen input where the proofs agree. Products may have to be exposed by reduction. Now take **a reduct V of U** displaying the path. Labelled confluence preserves the agreement there even if this uses a different reduction. If no R proof at p on V agrees there with that carried input, historical EP fails. The test still works if V has R sort p. There is no need to search all reducts of V.

Why? The original p proof gives an ordinary typing at p on V carrying the stated pairs. If V lacks R sort p we are done. Otherwise use the literal domain and body sort judgments on this finite path, including the siblings, in their actual contexts in V. If each ordinary sort judgment has the corresponding R proof, reassemble from the bottom to obtain the forbidden proof. No domain term changes. Thus one of these finitely many ordinary judgments must lack its R proof. At a literal sort both historical endings require that exact sort. Establishing absence on one subject can itself be unbounded.

**Necessity for [C085 Conflict](../research/claims/C085.md).** Every Conflict supplies this test, even with infinitely many sorts. We can require V to be R-sorted and every R sorting proof of V to disagree along the whole chosen prefix. With finitely many sorts we can additionally require V to have R sort p. This leaves Gone and AtLambda open.

## The path

Use [D, R](../research/problem.md) and the [labelled comparison](route-a-escape.md#a-finite-test-on-a-proof). Give each written product of a fixed starting term T a distinct identifier. For the ordinary proof record inputs with that identifier. Labelled reduction is confluent, since a labelled product is an inert constructor. Every plain reduction lifts. [Ordinary subject reduction with labels](route-a-escape.md#a-way-to-reject-recursive-candidates) carries the chosen inputs forward. None of this assumes R subject reduction.

**Which labels survive?** A visible path is a word in domain and body, starting at the root and traversing only literal product constructors. If a labelled term displays the word, every reduct displays it with the same product identifiers and labels. The terminal subterm reduces, and each declaration added by a body edge reduces componentwise. Induct on the word. For a nonempty word the root is a product. Every contraction is in a child, so project the reduction to both children. A body edge adds the domain projection to the telescope. Apply induction in the selected child. Consequently two labelled-convertible terms displaying a common word have identical labels there by joining them. Only one needs to display it for their common reduct to display it.

For example, (λz:0.0) (0→0) erases the argument product. Its path crosses an application. With this call as E, both E occurrences in Πx:E.Πz:x.Πy:E.y can contract, yet the three products on the body path persist.

A bad node in an R-valid context has a D proof at q, no R sort q below it, and cofinal sorting in R. That is, every reduct can reduce further to some R-sorted term, with the sort allowed to vary. Take T to be any reduct of a Conflict. Fix its ordinary proof at the missing sort. Starting here construct **one infinite path**, retaining this proof.

1. Expose a product. Indeed choose an R-sorted reduct. Comparing at distinct literal sorts leads to a product or a literal. At a literal the alternative axiom gives R sort q. Write the exposed product Πx:A.B with original ordinary inputs k,l.
2. Apply the [domain or body argument](../supplements/persistent-sorting/CofinalSort.lean#L69-L93) to these particular inputs. A is cofinally R-sorted by projecting formation. If no reduct of A has R sort k, choose A.
3. Otherwise fix **one** X below A with R sort k. Choose B under x:X. No Y below B has R sort l in that context. Such a Y would give Πx:X.Y at q immediately, without changing X.

The body is still cofinally R-sorted under x:X. For any body reduct request a sorted product further on, obtaining a typing under x:X′ with X ↠ X′. Pull it back by assigning x the reduced type X′ under x:X. More generally [pullback](../supplements/closed-world/WorldContext.lean) works for the **whole** later telescope reduced componentwise from an R-valid one, using the identity substitution. The chosen D inputs follow ordinary subject reduction and generation under the actual binders. These facts give the next bad node.

Every finite prefix therefore has a reduct displaying it, including the chosen reductions of the children. Let Z display this prefix and let U be **any further reduct of Z** carrying its own R sorting proof. For each selected edge, invert that proof on the products already visible in U. This gives an actual R premise on its child. By the visible path argument this child reduces from the chosen bad node in a componentwise reduced telescope. If its input matched the designated D sort, pullback into the original R-valid telescope would contradict the exclusion at that node. Longer prefixes extend the earlier reductions.

## Why agreement is forced but can come arbitrarily late

Take an R-sorted U after such a prefix. Compare its proof with the transported D proof. In the [finite comparison tree](route-a-escape.md#a-finite-test-on-a-proof) retain **both** sets of labels, plus the old product identifiers. The same induction works with tuples of labels. In particular the function case substitutes the raw labelled argument into the stored comparison, without new comparison nodes.

Follow the fixed path in this finite tree, always taking the selected input while the two inputs differ. A literal cannot stop the comparison. For any finite length a labelled reduct of T displays that many products on this path. Join it with the comparison endpoint after forgetting only the new R labels. All already exposed products persist with their identifiers and D labels. Thus the next inspected node cannot be a literal, and the labels agree with the fixed path **even past the prefix exposed in U**. Finite height forces a first equal input at some finite edge j.

The chosen R input at j comes from a product written in U. More precisely, through j the comparison can follow the syntax of U, taking the function at applications, the body at lambdas and the selected child at products. Count pending arguments, incrementing on application and decrementing on a lambda. At a product the count is zero. This follows directly from the comparison induction. An application consumes one stored lambda. Substitution can replace an equal leaf, but cannot insert any inspected unequal node. A variable with unique lookup cannot continue a mismatch.

**The hidden agreement and the later proof are separate.** At j we use the R tag from U as a record of the earlier choice only. We do not infer an R judgment on any contractum. Join U with a fixed bad prefix through j after retaining just the D labels and identifiers. Request an R-sorted further reduct V of this join. V reduces from the bad prefix, so the preceding inversion and pullback apply now through j to V’s **own** proof. They exclude agreement at j. On the other hand V also reduces from U. Lifting that path with both sets of tags and joining with the comparison tree preserves the original agreement at j on the visible path. This gives the test. For a finite palette choose p cofinal already at T and request it at both U and V. If no sort were cofinal one could join finitely many cones excluding all sorts.

**Copies.** The same argument removes the finite-palette assumption from the [earlier copy obstruction](route-a-escape.md#eliminate-one-class-at-a-time). For any positive n take a prefix beyond every finite occurrence and the first n occurrences of each recurring pair (original product identifier, chosen side). There are finitely many such pairs because T is finite. For any R proof after this prefix, j must be later. The pair there has occurred at least n times already. The original D input is the same each time. The n visible copies disagree with it and the product supplying j agrees. These are distinct copies in that R subject along the same path. This holds along any reduction from T by lifting it and using labelled confluence.

## Try to falsify the test

Arbitrarily late agreement, even for **every** R proof at p, is insufficient without the reduction from U to V. In [table 1563](route-a-forced.md#replay) take q = 0, p = 1. The axioms are 0:0, 0:1, 1:1 and the rules 000, 101, 110. In context V:p put

    b = 0                       B = (λz:p.z) b
    F(X) = V → (B → X)          G(X) = V → (b → X)
    Wᵢ ⇝ (λX:q.F(X)) Wᵢ₊₁ ⇝ F(Wᵢ₊₁)
    Mᵢ = (λX:q.G(X)) Wᵢ₊₁      Uₙ = Fⁿ(Mₙ) .

Use [C018](../research/claims/C018.md) at q. The fixed code uses only q:q and qqq. The open operator has type q→q because each arrow with domain V or B flips the body sort and two flips cancel. Every Wᵢ has R sort q. To get Uₙ from W₀ expose n layers, stop before the next operator call contracts and contract only the B under that lambda.

Follow codomains. The original proof uses p on B and the copied b. In Uₙ each retained B has **only** sort p by inversion. Inside Mₙ, X has only sort q and b has both. Its inner arrow takes sort p or q and the outer arrow flips it. Both assignments of the lambda form, and the result is that same literal sort since its body is a product. Thus both R sorts of Uₙ are available. In every R proof at p the first 2n codomain inputs are forced to differ from the original q proof. The next input inside the lambda still differs. Input **2n+2** at X agrees. This includes an agreement on a hidden product, duplicated from the same occurrence as every second visible product.

The earlier choice survives a join. Uₙ cannot reduce to Uₙ₊₁. To expose the next product it must produce the literal b where Uₙ₊₁ still has B. Both reduce to Fⁿ(G(Mₙ₊₁)). On this term the first agreement can be **either** 2n+2 or 2n+4. Take Mₙ₊₁ at q or p respectively. This defeats the proposed counterexample.

### Search and checks

Run `python3.12 -B experiments/route-a-closure/copies.py` with Python 3.12.5. The code uses the [60 two-sort tables](route-a-forced.md#from-72-tables-to-60-for-conflict). Require a surviving loss direction p to q, q:q, qqq and formation of q→p. There are 18 table and direction pairs.

Read a one-hole arrow expression from inside out. At each layer choose domain or body for the hole and one sort for the sibling. Track both singleton input sets through all possible rule outputs. Track {q} once more allowing one sibling to acquire both sorts. Require the first two runs to return their original singletons and the third to return both sorts. Remember the three sets and whether the change was used. Empty tracks cannot recover. Finite breadth-first search therefore decides existence at arbitrary length for this template.

Twelve pairs have a shortest word of length two, always two body steps with sibling p and the inner one changed. The others have no word. An independent check composes all reachable binary relations for prefixes and suffixes around the changed layer. It agrees on existence and shortest length without a depth bound. In every hit choose b to be a literal with both axioms. The rows (p,q) and (p,p) give exactly p and q respectively, (q,p) is empty and (q,q) allows q. The script checks formation for the hiding identity as well. These facts give the same argument as for 1563.

Two substitution implementations check the paths with product identifiers at depths 0 through 8. The search checks all first-agreement positions from the formation rules on 108 instances and 96 joins. It checks both literal sorts on each and tests the final expansion at (λz:q.z) q on Uₙ. This target has R sort q and contracts to q. Any R assignment of Uₙ is a literal sort by the product and lambda inversions above. No bounded failure is used as an unbounded exclusion.

**Next search.** Require two comparable stages and test the earlier agreed input after exposing it. A family with unrelated choices of when to reduce a sibling can pass all the separate delay tests.
