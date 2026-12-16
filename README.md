# TLCA 23 · Expansion postponement in pure type systems

**Can every use of conversion be replaced by reductions and at most one final expansion, keeping the exact context, term and type?**

**No, under the traditional abstraction rule.** In the one-sort system with ★ : ★ and product rule (★, ★, ★), a closed product has ordinary type ★. Neither the product nor any of its β-reducts has *any* type using reduction alone. Even one final expansion needs a reduction-only typing of the subject, so both possible endings fail.

[Paper (PDF)](output/pdf/paired-return.pdf) · [Editable LaTeX](paper/paired-return.tex) · [Paper review](reviews/paired-return-paper.md) · [Prior work](notes/paired-return-prior-work.md) · [Counterexample and proof](notes/2026-12-16-independent-test-of-the-paired-return.md) · [Precise rules](research/problem.md) · [Lean replay](experiments/paired-return-independent/replay.py) · [Original construction](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7756793530)

The [traditional abstraction rule](formal/FrontierResearch/Rules.lean#L76-L77) requires the product to have a sort in the same judgment. This answers [Poll’s Problem 5](https://kar.kent.ac.uk/21695/1/expansion_postponement_for_normalising_poll.pdf#page=4) for arbitrary systems. It leaves the classification-based variant separate and is compatible with the theorem for weakly normalising systems.

## Verify the counterexample

From the repository root with Python 3.12 and [Lean 4.33.1](formal/lean-toolchain) on PATH, run

```sh
LEAN_NUM_THREADS=1 python3.12 -B experiments/paired-return-independent/replay.py
```

The driver rebuilds ten imports in a fresh directory and sends the proof to Lean through stdin. Compare the [current SHA-256 hashes and checked statements](notes/2026-12-16-independent-test-of-the-paired-return.md#evidence) with the output. All seven axiom reports should list only `propext` and `Quot.sound`. The [16 December integration replay](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/139#issuecomment-7757924371) passed for the result recorded at `ae84370`. The general repository checks run separately.

The [historical audit](reviews/paired-return-audit.md) found no material defect. The [shorter proof](notes/paired-return-short.md) uses a lambda with 45.7% fewer subject nodes. Its type is still the original product. The [Lean certificate](reviews/paired-return-simplification.md) uses 11.02% fewer input bytes with the same public statements. The [self-contained 18-page paper (PDF)](output/pdf/paired-return.pdf) ([LaTeX](paper/paired-return.tex)) has an [independent mathematical and Lean-comparison review](reviews/paired-return-paper.md). A [prior-work survey](notes/paired-return-prior-work.md) found no prior counterexample under the traditional abstraction rule, while leaving scholarly priority unconfirmed because several historical full texts remain gated. External review remains welcome.

[Results and limits](docs/results.md) · [Repository checks](#reproduce-the-checks) · [Earlier papers](#working-papers) · [Branch audit and archives](docs/branch-audit.md)

## Why the counterexample works

Six contractions inside a well-typed product give the witness. Ordinary subject reduction preserves its type. In a purported reduction-only proof, the product premise of abstraction would force a strictly smaller proof for the next member of an infinite sequence. A finite derivation cannot contain that descent. The [earlier refutation of the printed arrow](research/claims/C001.md) alone left the historical question undecided.

**Prior work.** Pollack posed the conjecture. Poll treated normalizing systems. Barthe studied injective systems with a different abstraction premise. Gutiérrez and Ruiz related postponement to cut elimination. Villatoro’s continuation transformation assumes cut-free input. See [sources, exact hypotheses and page references](sources/README.md).

## Reproduce the checks

To check the repository, start at a clean commit and choose a new output directory outside the checkout.

```sh
python3.12 -B scripts/check.py
out="$(mktemp -d)/receipt"
python3.12 -B scripts/reproduce.py --output "$out"
echo "$out/receipt.json"
```

The [fresh-clone check](docs/reproduction.md#fresh-clone-reproduction) runs the manifest. The [finite diagnostic E001](experiments/records/E001.md) reports `UNKNOWN`, so the reproduction receipt records `INCONCLUSIVE` even when the gate passes. Run the [counterexample replay](#verify-the-counterexample) separately.

The optional [library check](formal/README.md) (`LEAN_NUM_THREADS=1 python3.12 scripts/check_formal.py`) has its own [kernel replay and axiom audit](reviews/replay-once.md#end-to-end-result). The weak normalization corollary also uses [Villatoro’s external theorem](research/claims/C017.md).

## Earlier results and working papers

These entries predate the counterexample. Questions describe the tests as originally posed. The [consequences for earlier tests](notes/2026-12-16-independent-test-of-the-paired-return.md#consequences-for-the-earlier-tests) distinguish failure of universal postponement from the separate question of failure at exactly round six.

<details>
<summary>Identity tests, binder arguments and reductions through C114</summary>

[A test with one erasing call](notes/2026-12-14-sort-marker.md) and [a characterization for polymorphic identity calls](notes/2026-12-14-identity-head.md) narrow the possible failures. The [domain replay](supplements/domain-lists/DomainLocate.lean) locates the relevant change.

[A normal predicate using its parameter at most once always passes](research/claims/C108.md). If the sixth-round test fails, two uses suffice for a counterexample. [Binder capture](notes/2026-12-14-binder-capture.md) gives a separate test equivalent to historical postponement. [Replay](supplements/binder-capture/replay-binder-capture.sh)

[Deleting one identity](notes/2026-12-14-sole-redex.md) gives an equivalent test for historical postponement. Can removing the only redex from a sorted term in the specified one-variable context leave a normal term with no reduction-only type? [Replay](supplements/sole-redex/replay-sole-redex.sh)

**Interim results · 14 December 2026.** [C091](research/claims/C091.md) narrows where a sorted normal return could first fail. [C092](research/claims/C092.md) reduces the historical question to a test with one fixed identity argument. A [separate sufficient condition](supplements/proof.md) excludes the conflict case for compatible specifications. The [finite checker](experiments/compatible-screening/README.md) tests this condition and provides certificates.

**[Which lambda requests are unavoidable? (PDF)](output/pdf/finite-plans.pdf)** · [Editable LaTeX](paper/finite-plans.tex) · [Lean](formal/FrontierResearch/FinitePlanTrap.lean#L49-L70) · [Review](reviews/finite-plans.md) · [Reproduce](#reproduce-the-checks)

**[Permanent loss at the same binder](research/claims/C114.md)** would already occur before applying any younger arguments. Every typable reduct on the earlier side must retain that redex. [Lean](formal/FrontierResearch/InteriorSupplyFinal.lean) · [Checks](reviews/interior-supply.md)

**[An interior binder](research/claims/C113.md)** would give one R-typed call whose contractum has no R type. Closed lambda annotations at every depth exclude such a loss in any PTS. [Lean](formal/FrontierResearch/DomainDescentFinal.lean) · [Checks](reviews/domain-descent.md)

**[Which argument fails?](research/claims/C112.md)** A loss would require a typed instance of the redex with a failed comparison between its domain and its actual argument's assignment. A path on that pair ends in permanent loss of one sort. [Lean](formal/FrontierResearch/ResidualCallLate.lean) · [Checks](reviews/residual-call.md)

**[Where a development could first lose a sort](research/claims/C111.md)** identifies a redex in the subject at each of two boundaries. It also excludes a class of dependent domains with arbitrarily many arguments. [Lean](formal/FrontierResearch/DependentReadLate.lean) · [Checks](reviews/dependent-read.md)

**[One annotation step](research/claims/C110.md)** suffices to test EP even when every reduct of the supplied expression has the same normal type. For predicates that retain typings, the proof also identifies where an extra use must survive. [Lean](formal/FrontierResearch/PredicateHeadTests.lean) · [Checks](reviews/predicate-head.md)

**[Two upper lambdas](research/claims/C109.md)** suffice to test historical EP in Ω⁺ and separately in ★. Their immediate contractum has a reduction-only sort. Could it later lose every typing permanently? [Lean](formal/FrontierResearch/UpperCallFinal.lean) · [Checks](reviews/upper-call.md)

**[How often must a predicate use its parameter?](research/claims/C108.md)** A normal predicate with at most one occurrence always passes the comparison below. A failure of the sixth round would need just two. [Lean](formal/FrontierResearch/PredicateUseSharp.lean) · [Checks](reviews/predicate-use.md)

**[One predicate](research/claims/C107.md)** now tests both historical postponement and the sixth round. The whole problem allows arbitrary closed predicates. The sixth round allows precisely the same test on normal predicates. [Lean](formal/FrontierResearch/PredicateBinderFinal.lean) · [Checks](reviews/predicate-binder.md)

**[One fixed identity](research/claims/C106.md)** suffices to test historical postponement. Its requested type is also fixed, with a single redex. Can contracting the call leave no typable reduct? [Lean](formal/FrontierResearch/FixedPredicateTests.lean) · [Checks](reviews/fixed-predicate.md)

**[Substitution at polymorphic types](research/claims/C105.md)** works at every expansion of ΠX:e.X → X and at nested trees of arrows and type quantifiers. This rules out a class of missing sorts at round six. The argument stops at that round. [Lean](formal/FrontierResearch/PolyReturnUse.lean) · [Checks](reviews/poly-return.md)

**[A criterion for each fixed system](notes/2026-12-14-cofinal-sort.md)** asks whether every reduct of a term sorted using reductions alone has a further reduct sorted that way. A [finite list of observers](notes/2026-12-14-dependent-packets.md) cannot sustain the proposed indexed loop under the stated assumptions. [Lean replay](supplements/persistent-sorting/replay-cofinal-sort.sh)

**[One free variable suffices](notes/2026-12-14-short-context.md)** for the test on λd:e.g e. The type of g is unrestricted. The [fixed regularity proof](notes/2026-12-14-fixed-regularity.md) and [finite unfolding analysis](notes/2026-12-14-finite-unfolding.md) explain why finite unfolding alone was insufficient. [Lean replay](supplements/persistent-sorting/replay-short.sh)

**[Recovery of assignments](notes/2026-12-14-sort-recovery.md)** holds when related sorts preserve outgoing axioms and the subject already has a reduction-only typing. The [separate Lean replay](supplements/sort-recovery/replay.sh) checks this criterion and its limits.

**[Permanent loss of sorting](notes/2026-12-14-persistent-sorting.md)** gives an equivalent test for universal failure in the fixed systems studied here. The C018 loop always recovers its ordinary sort under the stated assumptions. The [two separate Lean checks](reviews/persistent-sorting.md) cover the criterion and the loop.

**[When could the first permanent loss occur?](research/claims/C104.md)** A failed sixth-round test is equivalent to a restricted identity test reaching a lost normal form at any prescribed round from ten onward, keeping its original sort until then. The counterexample does not locate a failure at round six. [Lean](formal/FrontierResearch/NormalLossFinal.lean) · [Checks](reviews/normal-loss.md)

**[Round six and normal judgments](research/claims/C103.md)** are equivalent tests. A permanent loss on a restricted identity test that has a normal form would already force loss at six on some two-identity input. This equivalence alone decides neither test. [Lean](formal/FrontierResearch/PrincipalSupplyCriterion.lean) · [Checks](reviews/principal-supply.md)

**[Several dependent calls](research/claims/C102.md)** preserve cofinal sorting at identities such as the one at Πx:e.Πy:e.x. The final type can depend on any earlier sort argument. [Lean](formal/FrontierResearch/SortInputsCofinal.lean) · [Checks](reviews/sort-inputs.md)

**[An identity at a dependent product](research/claims/C101.md)** preserves cofinal sorting at Πz:e.z. Even when z becomes a product, the translated call can accept further arguments. [Lean](formal/FrontierResearch/LastCallCofinal.lean) · [Checks](reviews/last-call.md)

**[Two supplied identities](research/claims/C100.md)** suffice for the closed test. If historical EP fails, then for any n a test can keep its sort through n complete developments and lose all sorts permanently later. [Lean](formal/FrontierResearch/TwoActualIterate.lean) · [Checks](reviews/two-actuals.md)

**[Substitution in Ω⁺](research/claims/C099.md)** works at every expansion of Πz:e → e.h (z e), with e the fresh sort, even when ordinary types are ambiguous. [Lean](formal/FrontierResearch/FreshAppliedUse.lean) · [Checks](reviews/fresh-applied.md)

**[An applied argument](research/claims/C098.md)** can disappear as a separate term when a function contracts. In ★, every expansion of Πz:★ → ★.h (z ★) allows substitution at a compatible type. [Lean](formal/FrontierResearch/AppliedHoleTest.lean) · [Checks](reviews/applied-hole.md)

**[A dependent result](research/claims/C097.md)** can keep its sort when a variable receives the parameter as a whole argument. The other arguments can apply the parameter. A checked example uses a domain with no normal form. [Lean](formal/FrontierResearch/VisibleArgumentUse.lean) · [Checks](reviews/visible-argument.md)

**[One complete development](research/claims/C096.md)** suffices for a new closed test. Apply a lambda to the identity at a normal type. Its requested domain normalizes by a forced sequence of steps, all preserving its sort. Can the first development of the application lose all sorts permanently? [Lean](formal/FrontierResearch/ActualIdentityFinal.lean) · [Checks](reviews/actual-identity.md)

**[One closed declaration](research/claims/C095.md)** suffices to test the question. Both versions are arrows with the same normal domain. Can changing the declaration destroy every sort on every reduct of the remaining product? The new declaration has a closed normal inhabitant. [Lean](formal/FrontierResearch/SingleChangeFinal.lean) · [Checks](reviews/single-change.md)

**[A failure must keep going](research/claims/C094.md)** even when no normal form exists. In ★ each step leads from an application to a failure in the open codomain under a fresh variable. The argument has yet to be substituted. [Lean](formal/FrontierResearch/DependentSpineIdentity.lean) · [Checks](reviews/dependent-spines.md)

**[What could fail at round six?](research/claims/C093.md)** In the restricted identity test below, losing the original sort at that round requires two initial lambda arguments. The second must fail a compatibility test at a dependent declaration. The test allows infinitely many successive returns along independent arrows. [Lean](formal/FrontierResearch/DependentDomainSix.lean) · [Checks](reviews/dependent-domains.md)

**[One fixed closed argument](research/claims/C092.md)** suffices to test the historical question. Take H = ΠX:e.X → X and I = λX:e.λx:X.x. For normal m with x:H ⊢R m:e, does every reduct of (λx:H.m) I have a further reduct with some reduction-only sort? In a restricted family that still tests the whole question, the first five complete developments preserve sort e. [Lean](formal/FrontierResearch/ClosedReturnLong.lean) · [Checks](reviews/closed-returns.md)

**[What must go wrong inside a declaration?](research/claims/C091.md)** Convertible assignments survive dependent applications. A failure of the fixed tests requires a call in a source declaration with normal operands at a sorted normal product. Its argument must be a lambda outside the earlier sufficient classes. Losing a normal form alone cannot decide the question. [Lean](formal/FrontierResearch/DependentTransportCriterion.lean) · [Checks](reviews/dependent-transport.md)

**[Two substitution cases ruled out](research/claims/C090.md).** A normal sorted expression keeps its sort after one complete β-development if every supplied argument can use the developed declaration or a convertible, sorted chain of independent arrows with normal domains. A second proof covers higher-order functions even when one development leaves redexes. [Remaining test](formal/FrontierResearch/SupplyReturnSorted.lean) · [Checks](reviews/supply-returns.md)

**[One normal call](research/claims/C088.md)** suffices to test the universal question in a fixed extension of Ω, and separately the one-sort question in ★. The [Lean proof](formal/FrontierResearch/NormalTelescopeCriterion.lean) uses a normal product and a lambda that applies its parameter to a list of arguments. The return can have a normal reduct with no reduction-only sort. [Consequence of the counterexample](notes/2026-12-16-independent-test-of-the-paired-return.md#consequences-for-the-earlier-tests)

[The same five or seven nodes](research/claims/C089.md) can be kept on both sides of a substitution. The source declarations must all be normal. Supply closed normal terms for the older parameters and keep the remaining variables in order at convertible declarations. Under such a supply, λd:e.g e can lose every reduction-only typing. [Lean](formal/FrontierResearch/NormalTelescopeSubstitution.lean) · [Checks](reviews/normal-specialization.md)

[Two Lean proofs](research/claims/C087.md) exclude repeated parameters under a syntactic condition and identities at chains of arrows between normal nonproducts. They work in arbitrary specifications. [Precise criteria](formal/FrontierResearch/NormalReturnCriterion.lean) · [Checks](reviews/normal-returns.md)

</details>

<details>
<summary>Finite plans, substitution and application tests</summary>

**[Appendix F, pp. 17–18](output/pdf/finite-plans.pdf).** The normal application in [Theorem 11](research/claims/C085.md) cannot use the identity λz:e.z at a literal sort e. After any reduction, a further reduction can recover a sort under the hypotheses of [Theorem 16](research/claims/C086.md). The appendix leaves two other cases. [Lean](formal/FrontierResearch/LiteralIdentityCofinal.lean#L82-L104) · [Checks](reviews/literal-identity.md)

**[Appendix E, pp. 13–16](output/pdf/finite-plans.pdf).** [Theorem 11](research/claims/C085.md) gives three ways the historical rule could fail. Two require a type without a normal form. The third requires a normal call to pass a lambda and return a type whose normal form has no reduction-only sort. Functional specifications rule out one of the first two cases. The appendix gave no witness. [Lean](formal/FrontierResearch/LambdaInputCriterion.lean#L12-L122) · [Checks](reviews/lambda-input.md)

**[Appendix D](output/pdf/finite-plans.pdf).** If historical postponement fails, a path of failed typing requests must reach a term with no normal form or visit infinitely many failed applications in growing contexts. [Theorem 9](research/claims/C084.md) applies to arbitrary specifications. The theorem gives a disjunction. [Lean](formal/FrontierResearch/FailedReturnPolicy.lean#L67-L89) · [Checks](reviews/failed-return.md)

At each lambda, record a request to sort the type assigned to its body. [Historical postponement fails exactly when a nonempty family of requests meets every possible list at each member](research/claims/C081.md). Each list is finite. Any such family needs arbitrarily long contexts. Using [Barthe and Coquand’s loop](sources/README.md#a-looping-family-as-a-test-for-induction), one can follow requests indefinitely from a judgment that already has a proof. The [paired return](notes/2026-12-16-independent-test-of-the-paired-return.md#why-no-r-derivation-can-end-here) forces descent for every assignment.

**[Appendix B](output/pdf/finite-plans.pdf)** shows that the [five- and seven-node tests](research/claims/C082.md) alone cannot sustain such a family. However far the contexts grow, there must be a request with no reduct of either shape. [Lean](formal/FrontierResearch/RequestSupportTest.lean#L9-L51) · [Checks](reviews/request-support.md)

**[Appendix C](output/pdf/finite-plans.pdf)** narrows the possible failures further. At a shortest covering prefix, a reduct with normal binder domains must contain a lambda whose immediate body is an application that [retains a dependency or uses a different head](research/claims/C083.md). Under reflection the same holds for every reduct. [Lean](formal/FrontierResearch/LocalBodiesDomains.lean#L132-L146) · [Checks](reviews/local-bodies.md)

**[Testing substitution with five nodes (PDF)](output/pdf/sorted-body.pdf)** · [Editable LaTeX](paper/sorted-body.tex) · [Lean](formal/FrontierResearch/SortedBodyProbe.lean#L12-L102) · [Independent review](reviews/sorted-body.md) · [Reproduce](#reproduce-the-checks)

**What changed in [Appendix A](output/pdf/sorted-body.pdf).** Replace one variable F by the identity function. This can expose a product type and allow a new body to be typed. For the fixed body λd:e.x e, proving that substitution works for **every permitted input** would settle the [historical question](research/claims/C080.md). In this test no earlier typed body can yield that term, even up to conversion. [Lean](formal/FrontierResearch/IdentityMapTest.lean#L62-L78) · [Review](reviews/identity-map.md)

**Earlier equivalent question.** Use reductions alone in [Ω](research/claims/C024.md). Suppose I has a sort, a has type J and I reduces to J. Assume I cannot reduce to a product or a sort. Must there be a reduct v of a with both v : Y and Y : T for some Y and T? [This question alone is equivalent to historical EP for every specification](research/claims/C079.md). The test can use the normal argument g e in the five-node body k (λd:e.x). Even a single contraction at the root of I suffices.

**[When does one application test every function?](output/pdf/tracked-applications.pdf)** If a has sort e by reductions alone, a single application q a detects whether a stronger typing rule works uniformly. Assume e:e and the rule (e,e,e). This [exact local test](research/claims/C078.md) still works if we repeat the permitted changes to the assigned type. [LaTeX](paper/tracked-applications.tex) · [Lean](formal/FrontierResearch/ArgumentCriterionSort.lean#L78-L104) · [Review](reviews/argument-criterion.md)

**[A seven-node assignment and expansion postponement (PDF)](output/pdf/seven-nodes.pdf)** · [Editable LaTeX](paper/seven-nodes.tex) · [Lean](formal/FrontierResearch/NormalPairTest.lean#L48-L86) · [Independent review](reviews/seven-nodes.md) · [Reproduce](#reproduce-the-checks)

**What we proved.** It suffices to test one expression, **k (λd:e.g e)**, in [one fixed system Ω](research/claims/C024.md). Does it keep some type after [one identity contraction](research/claims/C070.md)? The same expression can be the [only type of f g](research/claims/C071.md) even when the type of f is already a product and both input types meet in one step. If [one-sort postponement](research/questions/Q014.md) fails, seven is the minimum size of an application assignment without a sort in that system. [Proof checks](reviews/seven-checks.md)

**[Substitution with one surviving argument (PDF)](output/pdf/one-survivor.pdf)** · [Editable LaTeX](paper/one-survivor.tex) · [Review](reviews/one-survivor.md)

**[Substitution for an expanded declaration](research/claims/C073.md).** If A reduces to Πz:C.h z, the old product premise can recover a typing for the copy of the argument that survives. This covers every lambda-free C in ★ and [some domains in arbitrary systems](formal/FrontierResearch/MarkedStopDomain.lean#L55-L74). [Lean](formal/FrontierResearch/MarkedStopSubst.lean#L104-L126) · [Checks](reviews/marked-stop.md)

**[Two contraction rules for reduction-only typing (PDF)](output/pdf/retained-arguments.pdf)** · [Editable LaTeX](paper/retained-arguments.tex) · [Review](reviews/retained-arguments.md)

**[Two rules for contracting calls](research/claims/C074.md).** They preserve the exact sort even in annotations. One permits a surviving function argument. The other checks when a piece becomes a tree of sorts after substitution. Together they handle [two expansions ending in h (z ★)](formal/FrontierResearch/DelayedTreeControl.lean#L8-L76). [Lean theorem](formal/FrontierResearch/DelayedTreeChain.lean#L55-L74) · [Review](reviews/delayed-trees.md)

**[When a reduced argument has the required type (PDF)](output/pdf/reduced-argument.pdf)** · [Editable LaTeX](paper/reduced-argument.tex) · [Review](reviews/reduced-argument.md)

An argument may need a beta step before its type matches. The proof allows earlier variables to stay open. Binding four of them gives a closed example where this method stops. [C075](research/claims/C075.md) · [Lean](formal/FrontierResearch/PrefixMatch.lean#L9-L44) · [Example](formal/FrontierResearch/PrefixControl.lean#L95-L124)

**[Changing a function type under a binder (PDF)](output/pdf/tracked-applications.pdf)** · [Editable LaTeX](paper/tracked-applications.tex) · [Review](reviews/tracked-applications.md)

The [four-page core](research/claims/C076.md) changes the type of x in λd:e.x d. [Appendix A](research/claims/C077.md) allows a sort or any term with no distinct reduct and no outer lambda. A [closed product](formal/FrontierResearch/VariableArgumentBoundary.lean#L32-L46) and a [closed normal lambda](formal/FrontierResearch/StationaryArgumentTyping.lean#L53-L70) show why each condition matters. The historical final expansion works in the lambda example. [Lean](formal/FrontierResearch/StationaryArgumentApply.lean#L40-L63) · [Checks](reviews/stationary-arguments.md)

**Earlier five-node question.** In the [five-node test](research/claims/C068.md#the-two-restricted-tests), W has sort e by reductions alone and contracts at the root to Πu:e.J with u unused. A second term of the same sort contracts to J in one step. Does J have any reduct typable by reductions alone? We can [exclude three cases](formal/FrontierResearch/PrefixMatch.lean#L80-L114) and [a fourth case](formal/FrontierResearch/VariableArgumentTest.lean#L70-L103) where the body proof can be reused after substitution. The prefix and W have no size bound.

</details>

## Related tests

<details>
<summary>Five nodes, substitution and common reducts</summary>

**[Five nodes](research/claims/C068.md).** In Ω, the normal subject λd:e.g e also tests the universal question. Five is the conditional minimum in ★ for an arbitrary ordinarily typable subject without a reduction-only type in a context valid by reductions alone. [Paper](output/pdf/five-nodes.pdf) · [Source](paper/five-nodes.tex) · [Lean](formal/FrontierResearch/SortArgumentFixed.lean#L32-L66) · [Checks](reviews/five-nodes.md)

**[Substitution](research/claims/C069.md).** One can wait to recover a sort until an abstraction needs it. Testing every ordinary argument would already require full postponement even in [a bare family](research/claims/C072.md) where substitution itself is immediate.

**[Three typed corners](research/claims/C066.md).** Contract either of two redexes in a closed term. The original and both results have the same sort by reductions alone. In the [hard case](formal/FrontierResearch/TypedDiamondTest.lean#L22-L23) neither result reduces to the other. Must they have a common reduct with any reduction-only type? [Paper](output/pdf/three-corners.pdf) · [Editable LaTeX](paper/three-corners.tex) · [Lean theorem](formal/FrontierResearch/TypedDiamondTest.lean#L85-L108) · [Paper review](reviews/three-corners.md) · [Proof and controls](reviews/typed-diamond.md)

**[Disjoint contractions](research/claims/C067.md).** The two contractions can occur in separate parts of a dependent product. Both can take bound variables at exactly their declared types. For this family, any typed common reduct gives a typing of the exact fourth product. [Lean criterion](formal/FrontierResearch/DisjointProductTest.lean#L49-L91) · [Individual inputs](formal/FrontierResearch/DisjointProductSides.lean#L49-L63) · [Checks](reviews/disjoint-products.md)

</details>

## Working papers

**Counterexample paper (16 December 2026).** **[A Counterexample to Historical Expansion Postponement in Pure Type Systems (PDF)](output/pdf/paired-return.pdf)** · [Editable LaTeX](paper/paired-return.tex) · [Paper review](reviews/paired-return-paper.md) · [Prior work](notes/paired-return-prior-work.md)

**Archive · 26 earlier papers.** The 26 PDFs and sources below predate the closed counterexample. For the negative answer, read the [counterexample paper](output/pdf/paired-return.pdf) or the [16 December proof note](notes/2026-12-16-independent-test-of-the-paired-return.md). New `.lean` and `.tex` additions remain gated by [`.exploration-mode`](AGENTS.md#exploration-mode-with-lean-testing-and-a-publication-freeze) (allowlisting `paper/paired-return.tex`).

<details>
<summary>Browse the earlier PDFs and editable sources</summary>

| Read the PDF | Editable source |
| --- | --- |
| [Which lambda requests are unavoidable?](output/pdf/finite-plans.pdf) | [LaTeX](paper/finite-plans.tex) |
| [Testing substitution with five nodes](output/pdf/sorted-body.pdf) | [LaTeX](paper/sorted-body.tex) |
| [Changing a function type under a binder](output/pdf/tracked-applications.pdf) | [LaTeX](paper/tracked-applications.tex) |
| [When a reduced argument has the required type](output/pdf/reduced-argument.pdf) | [LaTeX](paper/reduced-argument.tex) |
| [Two contraction rules for reduction-only typing](output/pdf/retained-arguments.pdf) | [LaTeX](paper/retained-arguments.tex) |
| [Substitution with one surviving argument](output/pdf/one-survivor.pdf) | [LaTeX](paper/one-survivor.tex) |
| [A seven-node assignment and expansion postponement](output/pdf/seven-nodes.pdf) | [LaTeX](paper/seven-nodes.tex) |
| [A five-node test for expansion postponement](output/pdf/five-nodes.pdf) | [LaTeX](paper/five-nodes.tex) |
| [Three typed corners and expansion postponement](output/pdf/three-corners.pdf) | [LaTeX](paper/three-corners.tex) |
| [Testing expansion postponement with a closed identity](output/pdf/closed-identity.pdf) | [LaTeX](paper/closed-identity.tex) |
| [One declaration suffices to test expansion postponement](output/pdf/one-declaration.pdf) | [LaTeX](paper/one-declaration.tex) |
| [Expansion postponement in one fixed specification](output/pdf/normal-domains.pdf) | [LaTeX](paper/normal-domains.tex) |
| [Active sorts and product results](output/pdf/active-results.pdf) | [LaTeX](paper/active-results.tex) |
| [Odd walks and expansion postponement](output/pdf/odd-walk.pdf) | [LaTeX](paper/odd-walk.tex) |
| [Substitution at a reduced type](output/pdf/result-family.pdf) | [LaTeX](paper/result-family.tex) |
| [Where an odd return must go](output/pdf/component.pdf) | [LaTeX](paper/component.tex) |
| [Closed walks in the product rules](output/pdf/signed-rules.pdf) | [LaTeX](paper/signed-rules.tex) |
| [Alternating product rules](output/pdf/alternating-products.pdf) | [LaTeX](paper/alternating-products.tex) |
| [One unused binder](output/pdf/one-unused-binder.pdf) | [LaTeX](paper/one-unused-binder.tex) |
| [One application of two variables](output/pdf/two-variables.pdf) | [LaTeX](paper/two-variables.tex) |
| [Keeping the codomain under the binder](output/pdf/stored-codomain.pdf) | [LaTeX](paper/stored-codomain.tex) |
| [When one sort suffices](output/pdf/one-sort.pdf) | [LaTeX](paper/one-sort.tex) |
| [Passing one lambda to another](output/pdf/passing-a-lambda.pdf) | [LaTeX](paper/passing-a-lambda.tex) |
| [One open call tests cofinality](output/pdf/one-open-call.pdf) | [LaTeX](paper/one-open-call.tex) |
| [One test for expansion postponement](output/pdf/parallel-development.pdf) | [LaTeX](paper/parallel-development.tex) |
| [One codomain for two premises](output/pdf/one-codomain.pdf) | [LaTeX](paper/one-codomain.tex) |

[Paper guide and reviews](paper/README.md) · [Two-variable Lean proof](formal/FrontierResearch/PairTest.lean) · [Edition checks](reviews/editions.md)

</details>

## Further results

<details>
<summary>Earlier tests and sufficient conditions</summary>

**[Testing expansion postponement with a closed identity (PDF)](output/pdf/closed-identity.pdf)** · [Editable LaTeX](paper/closed-identity.tex) · [Lean](formal/FrontierResearch/ClosedIdentityTest.lean#L62-L69) · [Review](reviews/identity-paper.md)

[One closed application](research/claims/C064.md) tests the historical conjecture. Apply **λg:(X → Y). λx:X. λd:b. g x** to the identity at X. If the call has a reduction-only type, must some reduct after its first root step have one too? An answer on any such reduct already gives a typing at the first step itself. Only X and Y vary. Their sizes are unbounded.

**[An earlier test](research/claims/C065.md).** Two convertible closed terms each have a reduction-only type. Must they have a common reduct with any reduction-only type? This is equivalent to historical postponement. In the fixed test it suffices to consider [two products where neither reduces to the other](formal/FrontierResearch/SameSubjectPairs.lean#L11-L21). A raw common reduct always exists. Its typing is the extra requirement. [Proof](formal/FrontierResearch/SameSubjectPairs.lean#L44-L75) · [Review](reviews/same-subject.md)

**[One declaration suffices to test expansion postponement (PDF)](output/pdf/one-declaration.pdf)** · [Editable LaTeX](paper/one-declaration.tex) · [Lean](formal/FrontierResearch/SingletonTest.lean#L144-L162) · [Review](reviews/one-declaration.md)

In [a fixed extension by two sorts](research/claims/C062.md), assume X has reduction-only sort a in the empty context. If λd:b.x has an ordinary type under just x:X, must it have some reduction-only type there? This is equivalent to the full historical question. X has no size bound. [Example and checks](reviews/singleton.md)

In [the earlier fixed system](research/claims/C054.md), it suffices to ask whether **λd:r.x** has any reduction-only type whenever it has an ordinary type in a reduction-only valid context. That term has three nodes. Even when every earlier declaration passes its own test, the full question reduces to typing [one seven-node product](research/claims/C060.md). Its inner sort comes from an arbitrary finite table. The paper gave no explicit failing instance. [Lean proof](formal/FrontierResearch/ExtraArgument/Fixed/Sharp.lean#L115-L135) · [Review and limits](reviews/parallel-integration.md)

**[Earlier paper on a fixed specification](output/pdf/normal-domains.pdf).** Under [one condition on the product rules](research/claims/C051.md), it suffices to test applications of two variables in the original system. The same condition makes three tests about reaching a product or contracting one call equivalent to postponement. The condition relates the tests without proving that they pass. [Source](paper/normal-domains.tex) · [Lean](formal/FrontierResearch/DomainTable.lean#L81-L93) · [Review](reviews/normal-domains-paper.md)

**[Active sorts and product results (PDF)](output/pdf/active-results.pdf)** · [Standalone LaTeX](paper/active-results.tex) · [Lean theorem](formal/FrontierResearch/InertModel/Quiet.lean#L53-L58) · [Paper review](reviews/active-results.md)

**A sufficient condition.** From each product rule’s result draw two arrows to its inputs. A walk is odd if it takes an odd number of domain arrows. Call p active if p:q is an axiom and some rule has second input q. **Historical postponement holds when no odd closed walk reaches a sort that is both active and a product result.** This strengthens the [earlier criterion](research/claims/C045.md). [Proof](research/claims/C048.md) · [Lean](formal/FrontierResearch/InertModel/Quiet.lean#L24-L58) · [Five-sort example](formal/FrontierResearch/InertModel/LeafTest.lean#L24-L66) · [Review](reviews/leaf.md)

**Limit of this condition.** With ★:★ and (★,★,★), the same sort has all three properties. The counterexample settles [that case](research/questions/Q014.md) and, by equivalence, refutes the [general substitution test](research/claims/C029.md).

* [A test with one contraction in each declaration](research/claims/C059.md) works inside a broader class of specifications. [Four-sort control](formal/FrontierResearch/InertInput.lean#L206-L222)
* [Substitutions](research/claims/C055.md) give a test for [one abstraction](research/claims/C056.md) and a descent by [two declarations at a time](research/claims/C058.md) for matching nested cases.
* [Blocked calls](research/claims/C052.md) reduce to [one change of a closed function](research/claims/C061.md). A real change of choices can still leave every path finite. [Unverified arguments and objections](notes/parallel-readings.md)

* [Four tests in one specification](research/claims/C051.md) uses a normal domain in an auxiliary declaration. The two-variable equivalence holds under a weaker rule condition. A partial column gives three further equivalences. [Lean](formal/FrontierResearch/DomainTable.lean#L81-L93) · [Examples](formal/FrontierResearch/DomainTest.lean) · [Review](reviews/normal-domain.md)

* [A weaker condition for two variables](research/claims/C050.md) combines two necessary paths through the rules. When the condition holds, the two-variable test is equivalent to historical postponement in that same system. [Lean](formal/FrontierResearch/PairedFit.lean#L9-L31) · [Strict example](formal/FrontierResearch/PairedFit.lean#L34-L100) · [Review](reviews/paired-fit.md)
* [Changing a sort after reduction](research/claims/C049.md) traces failure on every reduct to a pair of equal sorts with an actual failed sorting. [Lean](formal/FrontierResearch/PairedSort.lean#L161-L185) · [Review and resolved objection](reviews/paired-sort.md)

* [Substitution at a reduced type](output/pdf/result-family.pdf) gives a sufficient test on result types for substitution and change of declaration. [Lean](formal/FrontierResearch/FamilySubst.lean#L78-L102) · [Proof review](reviews/result-family.md) · [Paper review](reviews/result-family-paper.md)
* [Five-node assignment](research/claims/C047.md). Any historical failure would yield one normal assignment of minimum size in a finite extension. The reduction gives an existence result. [Lean](formal/FrontierResearch/PairWitness/Failure.lean#L89-L104) · [Infinite visits and why they still pass](research/claims/C053.md)
* [Identity arguments](research/claims/C046.md). An infinite path would require repeated uses of supplied identities. [A typed loop](formal/FrontierResearch/WrappedCalls/Loop.lean) rules out the simpler argument that counts unused supplies too. [Remaining condition](research/questions/Q044.md)

[Argument tests at a returned variable](research/claims/C042.md) · [One function argument](research/questions/Q040.md) · [Direct calls](research/claims/C040.md) · [Identity wrappers](research/questions/Q038.md)

</details>

[Results, limits and earlier tests](docs/results.md) · [Printed rule counterexample](research/claims/C001.md) · [Current state](STATE.md) · [Earlier plan](research/PLAN.md) · [Research index](research/INDEX.md)
