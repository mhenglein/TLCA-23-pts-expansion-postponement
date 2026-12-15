# A conflict must type copies differently

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Replay](../experiments/route-a-closure/escape.py) · Informal. Historical EP remains open.

**Necessary condition for [C085 Conflict](../research/claims/C085.md).** Take a finite sort set. In a fixed context let H have ordinary sort q, be cofinally R-sorted, and have no reduct of R sort q. For **each** starting reduct T of H there is a further reduct V such that

* for **every** U below V, every reduction path T ↠ U and every R sorting proof of U, two product occurrences in U descend from one product occurrence of T and use **different input pairs** in this proof.

The path need not go through V. Cofinality makes the conclusion nonvacuous. Only inputs matter in this test. This applies with dependent binders and arbitrary arguments. It does not cover Gone or AtLambda.

## A finite test on a proof

Use [D and R](../research/problem.md). Label each product in the **subject** of an R derivation by the input sorts i,j of its actual formation. At a lambda use formation inversion on the introduction premise for its annotation. Keep the context and assigned type plain. Ignore final assignment reductions. At a product these cannot change a literal sort. Treat Πᵢⱼ as distinct inert constructors. Erasure forgets the labels. Every plain reduction path lifts by copying labels in substitution. Labelled β is confluent by the ordinary parallel reduction proof, with one unchanged constructor case per pair.

Define a finite tree on a labelled term u and sorts p,q. The allowed nodes are

1. p = q, with no condition on u.
2. u is a literal with both axioms.
3. u is Πᵢⱼ x:A.B, with rules (i,j,p) and (k,l,q) and trees on (A,i,k) and (B,j,l).

A tree survives **any** raw substitution and any further labelled reduction. Only products and literals are inspected above unrestricted leaves. Its height is zero at equality and otherwise one plus the maximum child height, taking the empty maximum as zero.

**Comparison.** Given a labelled R proof at p and a D proof at q of the same subject, the labelled subject reduces to a term with such a tree. Here is a direct argument adapted from [ordinary comparison](../supplements/sort-lift/LiftCompare.lean). It also works with an ordinary first proof labelled by its own formation inputs, or with separate specifications on the two sides, using the respective axioms and rules.

Induct on the common syntax with arbitrary assignments. Use one of three descriptions.

* The assignments are convertible.
* They are convertible to sorts p,q and the subject reduces to a tree as above.
* The subject reduces to λx:A.b, both assignments are convertible to products over the erased A, and b has a description for the two bodies of those products.

Descriptions survive raw substitution, prepending a reduction and converting either assignment. For R use ordinary soundness and generation, retaining the original inputs at subject products. Lookup is unique. Literals use the second description. At a product apply induction to its components at the actual formation inputs. At literal assignments the third description is impossible. Reduce both parts to the supplied trees inside the product, leaving equal pairs alone. At a lambda prepend the binder. At a call compare the function at the two product assignments. Convertible products give convertible instances. The sort case is impossible. In the lambda case substitute the raw argument in the **stored** body description and prepend the call reduction. Product injectivity gives the required conversions. There is no recursion on the contractum. At distinct literal assignments only the second description remains.

This spells out the descent in the [two-table test](route-a-forced.md#a-candidate-and-its-falsifier). There, rules 010 versus 111 force a proper domain subtree each time. Reduction can enlarge the subject without increasing the stored height.

## Eliminate one class at a time

Write Tree(v,p,q) for the test above and |v| for erasure. Two elementary inductions are useful.

* If Tree(v,p,q), |v| ↠ |w| and v ≡ w by **labelled** conversion, then Tree(w,p,q). At equality stop. A literal stays that literal. At a product the plain path preserves its root and projects to two plain paths. A labelled common reduct forces the same root tag and gives labelled conversion of each child. Recurse on the two trees.
* If Tree(w,p,q) and **w itself** carries an R sorting proof at r with these tags, then it has R sort q provided p ≠ q or r = p. At equality use the given proof. At a literal use the wanted axiom in the R-valid context. At a product invert this proof on w to obtain the two R premises at i,j from its tag. Induction on the children applies even at equality, since these are exactly their source sorts. Reassemble with (k,l,q). The domain **term** stays identical, so the body proof stays in its context.

In the cone below T, take any one labelled β-convertibility class. If it contains no labelled R sorting proof there, skip it. Otherwise take such a proof on W at p. Ordinary subject reduction gives W:q in D and p ≠ q. Expose the finite comparison tree by a labelled reduction W ↠ Z.

If a further plain reduct of Z has its **own** R sorting proof in this same class, write w for its labelled subject. The first induction gives Tree(w,p,q) from Tree(Z,p,q). The second gives R sort q on w, a contradiction. Thus this class is absent below Z. Neither induction transports an R derivation through reduction. Z itself need have no R typing.

Repeat for any finite list of classes. In particular list all labellings of T by pairs of sorts, even untypable ones. If any R proof below the final V used the same pair on all surviving copies of each original product along some path from T, put those pairs on the origins and label erased products arbitrarily. Lifting the path gives exactly the excluded class. This proves the claim. With infinitely many sorts one may still exclude any **given finite list**. This gives no joint exclusion for all labellings of T in that case.

## A way to reject recursive candidates

The following calculation is only for **unused arrows in one fixed R-valid context Γ**. A state v has a starting sort p(v). Each of its instances has a chosen ordinary proof at p(v) in Γ. Label its subject by that proof. Each leaf is a fixed literal or a fixed variable declared at a literal sort. Every other state has a fixed pair of children a,b with rule (p(a),p(b),p(v)). For **every** instance require a labelled reduction to exactly

    Π with tag (p(a),p(b)), domain A, body the weakening of B.

Here A and B are themselves chosen labelled instances of a and b in Γ. Instances may vary with the call. In particular B does not use the binder. The product-copy obstruction above does not have this restriction.

At every state v start with p(v). At variables use their declared sort and at literals use **all** their axioms. Close under all product rules on the two child sets, adding each possible output to the parent. Use only finite constructions. This **least** solution equals the ordinary sorts at some reduct for each instance. If the chosen sorts are cofinally supplied in R, the same sets are exactly the cofinal R sorts.

* For the forward inclusion choose the two sorted reducts A′ and B′ **in Γ**, weaken B′ under x:A′ and form A′→B′. This gives an ordinary sort below the given instance. For cofinal R inputs first join any requested reduct with the designated arrow by raw confluence. The join is A₁→B₁ with A ↠ A₁ and B ↠ B₁ after erasure. An unused variable stays unused. Obtain R-sorted A′,B′ below A₁,B₁ in Γ by cofinality, then use exactly that weakening and formation. No R context conversion is needed.
* For the converse, lift the path to the alternative ordinary typing, carrying the labels on the original proof. Ordinary subject reduction preserves this labelling. To see this, type labelled subjects with plain contexts, plain assignments and plain conversion. Check the recorded inputs at products. At lambdas also type the labelled annotation at some sort. Substitution copies the argument proof at variable uses and extends under binders. For a root β step convert the argument to the written domain by product injectivity, substitute, then convert to the original result, sorted by [resultSort](../formal/FrontierResearch/Subject.lean). For changes under a binder use ordinary context conversion by the identity substitution. At a changed application argument convert the new instance back to the old sorted result. These are the usual [subject reduction cases](../formal/FrontierResearch/Subject.lean), with no change to retained product inputs.
* Compare the transported proof with the alternative. The finite tree forces every required change. At an unequal product the **transported original inputs** agree with the designated transition. Indeed both labelled products are reducts of the same labelled instance, so labelled confluence identifies their tags and joins the children. The alternative inputs may differ. Descend the **same raw tree** at the children. Maintain labelled convertibility to the designated instance weakened under the intervening binders. The next labelled exposure again joins by confluence, and this raw comparison uses no typing in changed contexts. Equality supplies the starting sort. At a literal take the axiom, and a variable cannot expose either constructor. Thus the new sort enters after finitely many formations. Cofinal R sorts are ordinary sorts at some reduct by soundness.

This works also for infinite graphs. Ordinary sorting of an arbitrary limit of labels is not assumed. The input labels on the unfolding must be justified by one ordinary proof per instance. The equations alone do not do this.

### Falsification

In [table 3193](route-a-forced.md) use k:0→1, K = k (1→1). Its only ordinary sort is 1. It is normal and its argument **requires 110** to have sort 0. Omitting that rule, as in table 2169, destroys the ordinary premise for K.

Use [C018](../research/claims/C018.md) at 0 with body X→K in context X:0. Each Wᵢ has R sort 0 and unfolds to Wᵢ₊₁→K. In the operator the arrow uses 010. The fixed code uses 0:0 and 000, so label every other product 00. Replacing the operator at its unchanged type 0→0 leaves that proof intact. The head computation copies the operator into the next call and exposes its tagged product. K has no reduct exposing a product or literal, so the same tree argument treats it as a leaf of sort 1. Equivalently one can allow any such leaf with just its starting ordinary sort below it.

The greatest solution allows both sorts by 110 and 111. The least stays at 0 by 010. Hence **no reduct has ordinary sort 1**, despite the actual use of 110 in the same term. For the control change the body to (X→0)→K, using 000 then 010. One unfolding gives R sort 1 by 001 then 111. For this call A and its unfolded form Y, the [two-binder test](route-a-forced.md#a-candidate-and-its-falsifier) gives f(A):T(Y,1) directly in R. The target (λz:1.z) T(Y,1) instead needs the last expansion. It has R sort 1 and reduces to T(Y,1), while every R assignment of the lambda is a product.

**Dropping label agreement breaks the raw test.** In table 211 (0:0, 0:1, rules 000, 010, 011), let B = (λz:0.0) 0. The raw term 0→B tagged 01 passes Tree at 0,1 with two equal children by 010 and 011. But B has only R sort 0, so the actual R proof uses 00 and the product lacks R sort 1. This tests a deliberately invalid tag. It supplies no D judgment at 1. Among all 4,096 tables, 169 admit such a false conclusion for this term with some tag and two equal children.

A split by itself also gives false positives. In table 147 (0:0, 0:1, rules 000 and 011), put N = 0→0. Then (λz:0.z→z) N : 0 reduces to N→N. At sort 1 the two copies of N necessarily use distinct input pairs 00 and 01. At sort 0 both use 00. Both literal sorts are available directly on the reduct.

### Replay

Run `python3.12 -B experiments/route-a-closure/escape.py` with Python 3.12.5. No sampling. On each of the [60 tables](route-a-forced.md#from-72-tables-to-60-for-conflict) enumerate ordered systems of one or two arrows. Each row must mention the next state cyclically. The two inputs range over states, two variables and two literals. Count each legal vector of starting sorts separately. An independent enumeration of all fixed points above each vector checks both extremes.

| States | Legal vectors | Greatest exceeds least | Also pass the earlier pair test |
| --- | ---: | ---: | ---: |
| 1 | 496 | 98 | 50 in 32 tables |
| 2 | 9,100 | 2,050 | 1,122 in all 60 tables |

The last column requires a surviving direction at each strict state and a finite comparison if we forget the prescribed inputs. The two ordinary rules must agree on each unresolved child occurrence. Separate occurrences may use different labels. The discrepancy in these rows cannot be used as an ordinary typing in a realization with the specified labels. These are abstract systems. This calculation eliminates no entire table.

Two β implementations check the marked operators at stages 0–3. The direct check verifies the premises for both positive endings at each stage. Blind search capped at 32 assignments per lambda and 50,000 queries returns UNKNOWN on six of those eight targets. The unbounded conclusions use the arguments above.

**Next search.** Force a change of input pairs on duplicated products inside the recursive computation. Repeating an operator with one fixed choice of inputs cannot produce the discrepancy above.
