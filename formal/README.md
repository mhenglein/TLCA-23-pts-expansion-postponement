# Check the rule comparison

Use Lean 4.33.1 with Lake and Python 3.11 or later. No additional Lean packages are needed. From the repository root run

```sh
python3.12 scripts/check_formal.py
```

The checker compares the actual axiom sets to [the inventory](audit.json) and checks that the compiled library imports every local source. It then runs `leanchecker --fresh FrontierResearch` once on the whole import closure. [Coverage evidence](../reviews/replay-once.md) The original printed-rule comparison uses no axioms. The inventory gives the exact dependencies for the later results.

[Rules](FrontierResearch/Rules.lean) defines the two typing relations and the two possible final steps. [The witness](FrontierResearch.lean) proves separation. EP itself is a proposition, still open here.

## Historical rule

[Beta](FrontierResearch/Beta.lean) proves the raw confluence and substitution facts. [Regular](FrontierResearch/Regular.lean) proves ordinary type correctness. [Repair](FrontierResearch/Repair.lean) proves EP equivalent to Match for each specification. Match itself remains open. The positive direction supplies the sort derivation for the unique allowed final expansion.

The audit for confluence, ordinary regularity, the criterion and the sufficient condition reports exactly propext and Quot.sound. Extracting a counterexample from failure also uses Classical.choice. No nonstandard axioms are allowed.

## Application criterion

[Application](FrontierResearch/Application.lean) proves sufficiency of Apps. [Subject](FrontierResearch/Subject.lean) proves ordinary subject reduction and soundness of R, then derives EP ↔ Apps and the classical failure criterion. The audit requires propext and Quot.sound for these results, plus Classical.choice for the failure criterion.

## Direct calls

[Root](FrontierResearch/Root.lean) proves EP ↔ Calls. The context is fixed and the function is already a lambda. The proof uses the full hypothesis for paths after contraction. Both audited declarations depend exactly on propext and Quot.sound.

## Parallel steps

[Parallel](FrontierResearch/Parallel.lean) proves two equivalences. The first test asks for a further R typing after one parallel step. The second asks only about complete development of an introduced lambda, allowing context reduction. The latter remains open. The seven audited declarations in this module use precisely propext and Quot.sound.

## Coordinating the two developments

[Development](FrontierResearch/Development.lean) proves one complete development preserves R typing on a fragment with a domain check at visible redexes. [Delay](FrontierResearch/Delay.lean) proves a sharp lower bound for all parallel paths in a family outside that fragment. It includes the successful case of one proper domain reduction and the eventual typing for each example. The audits of forget and tick use propext alone. The eleven other new audits use propext and Quot.sound.

## Exact development bound

[Budget](FrontierResearch/Budget.lean) decorates R proofs with natural numbers. Grade coverage and erasure hold without hypotheses. The criterion is EP ↔ Fixed. Each graded judgment specifies exactly which developed term must have which iterated type. The stronger substitution bound, the product criterion, and a sharp family of controls are also audited. Budget.forget uses propext alone. The other nine new audited declarations use propext and Quot.sound. Neither Fixed nor Products has been proved unconditionally.

## Growth of the grade

[Growth](FrontierResearch/Growth.lean) exhibits a closed input of grade zero with minimum grade n after one complete development. The lower bound quantifies over every possible result type and uses propext and Quot.sound. The audits for input, expose, upper and second report only propext.

## Restricting the contractions

[Residual](FrontierResearch/Residual.lean) proves projection of selected parallel steps and paths across unrestricted reductions. [Layers](FrontierResearch/Layers.lean) extends sort preservation using an earlier family of permitted contractions. It covers all the delay examples at level two. The final matching hypothesis forces all annotations in a one-sort example. The audits for base, Control.witness and Control.barrier use no axioms. The other fifteen new entries report propext and Quot.sound.

## One open test for raw paths

[Probe](FrontierResearch/Probe.lean) shows that a single path forces cofinality under substitution and projection. It checks the two different annotations, a typed identity, the product implication for historical EP, and the negative identity-relation control. The premises audit is axiom free. The other eight entries use propext and Quot.sound.

## Paths with ordinary typed substitution

[Erasure](FrontierResearch/Erasure.lean) checks cofinality on ordinary typed inputs via a fresh erased argument. The version with three open variables requires a hypothesis on product rules. The two-sort control shows that one cannot simply omit the hypothesis. Both EP criteria still require product formation. Control.input has no axioms. The other twelve audited declarations use propext and Quot.sound.

## Passing a lambda at the exact domain

[Root.ofCombine](FrontierResearch/Root.lean) exposes the fixed-context application case of the existing proof. [Functions.criterion](FrontierResearch/Functions.lean) reduces historical EP to requests after exact substitution of a lambda. Functions.disjoint proves EP whenever product result sorts and product domain sorts are disjoint. The flat example genuinely needs expansion. Control.exposed uses propext alone. The other ten new audit entries use propext and Quot.sound.

## Context order

The mathematical judgments append the newest declaration on the right. [Rules](FrontierResearch/Rules.lean) stores the list in reverse order. Thus Γ,x:A is `A :: Γ`, and the new variable is `var 0`. Existing variables and their declarations are shifted when the context grows.

## Application sequences and product ranks

[Spines](FrontierResearch/Spines.lean) proves a criterion using finite lists of arguments. [Ranks](FrontierResearch/Ranks.lean) constructs a class of arguments satisfying it if a product has strictly higher rank than its domain and at least the rank of its codomain. The rank assignment is on sorts. All 22 public theorems in these files have exact audit entries. Spine.mono, Spine.change, Test.empty, Test.change, grow, lower and Control.higherOrder use no axioms. The other fifteen use propext and Quot.sound. See [the proof and its limits](../research/claims/C014.md).

## Forgetting sort names

[Collapse](FrontierResearch/Collapse.lean) maps all sorts to the one sort of Delay.P and proves that reductions lift back. [Uniqueness](FrontierResearch/Uniqueness.lean) isolates an ordinary product formation condition and proves it under either functionality or availability of products for every pair of sorts. [Reflection](FrontierResearch/Reflection.lean) restores the exact image of an assigned type using that condition. Its final two equivalences concern EP for classes of specifications. They leave EP in Delay.P undecided. [Full argument](../research/claims/C015.md). Of 27 new public theorems, Reflection.oneSort is axiom-free. Collapse.renames and Uniqueness.lookupEq use only propext. The remaining 24 use propext and Quot.sound.

[ManySorts](FrontierResearch/ManySorts.lean) exhibits a specification satisfying EP but failing exact restoration. The source and one-sort typings setup and image use no axioms. The four theorems ep, noImage, notReflects and result use propext and Quot.sound. [Example and proof](../research/claims/C016.md).

## Normalization of binary marks

[Intrinsic.postponement](FrontierResearch/Intrinsic.lean) assumes strong normalization of typed subjects with a binary mark and concludes historical EP. It does not assume functionality. [C017](../research/claims/C017.md) identifies the separate external theorem supplying the premise in weakly normalizing systems. This source checkout contains no axiom for that theorem and does not depend on the external project.

[Marks](FrontierResearch/Marks.lean) proves the accessibility induction. [Decoration](FrontierResearch/Decoration.lean) retains introduction codomains and simulates reductions. [MarkedEP](FrontierResearch/MarkedEP.lean) restores inference under accessible decorations. [Binary](FrontierResearch/Binary.lean) types them in a representation using a fully applied fresh symbol. Intrinsic checks saturation and returns to the binary constructor. [MarkChecks](FrontierResearch/MarkChecks.lean) supplies a local product criterion, a typed example and a raw divergence control.

The 30 additional declaration audits include 11 without axioms. These are the six in Marks, Decoration.forget, Binary.project, MarkChecks.Control.exampleTag, MarkChecks.Control.discarded and Intrinsic.injective. The other 19 use propext and Quot.sound. [Clean verification and reviews](../reviews/marks.md).

## A typed test for descent through a stored type

[Jump](FrontierResearch/Jump.lean) and [MarkedEP](FrontierResearch/MarkedEP.lean) prove EP if every judgment has a decoration accessible under the selective relation. The earlier result for strong normalization follows. [Loop](FrontierResearch/Loop.lean) gives two head computations and a closed initial term. [Certify](FrontierResearch/Certify.lean) proves the R checker sound and checks this particular term in the kernel. Its fuel 28 is sufficient for one positive certificate. A negative test is backed by a separate impossibility proof. There is no completeness claim for the checker. [LoopTest](FrontierResearch/LoopTest.lean) rules out every accessible decoration for a specific closed identity, even though it has a direct R proof.

Of the 20 new audit entries, Jump.accessible, Loop.left and Loop.unfoldCall use no axioms. Certify.witness uses propext. The other 16 use propext and Quot.sound. The earlier public statements are unchanged. See [C018](../research/claims/C018.md).

## Two independently declared variables

[Pair.Test](FrontierResearch/Pair.lean) asks for an R-sorted result of f x whenever that application is typable in R. In newest-first order the context is the shifted W, then U, then Γ. Both W and U are sorted in Γ. [Companion](FrontierResearch/Companion.lean) handles ordinary sort compatibility. [Guard](FrontierResearch/Guard.lean) adds a sort and proves reflection on old syntax. [GuardTest](FrontierResearch/GuardTest.lean) forces the desired sort of a reduct in that extension.

[PairTest.criterion](FrontierResearch/PairTest.lean) equates the two universally quantified propositions. The per-specification sufficient condition uses the original test and its versions for the extensions. Controls check a product at a terminal sort, two result types, a genuine difference of input sorts and a direct repair. The 18 new audit entries all use exactly propext and Quot.sound. [Proof](../research/claims/C019.md) · [Review](../reviews/pair.md).

## How far the sorting proof must descend

[Descent](FrontierResearch/Descent.lean) extracts a finite trace from each R proof. Its cost counts moves from a lambda to its introduction product on a specified branch. [Forcing](FrontierResearch/Forcing.lean) proves that every reduct of one pattern forces a further visit. [Stream](FrontierResearch/Stream.lean) constructs one step in a family of closed declarations. [DescentTest.sharp](FrontierResearch/DescentTest.lean) attains the minimum n for every n. The theorem refute in the same file is conditional on an infinite sequence with one fixed initial term. The finite construction does not provide it. All 22 new audit entries use exactly propext and Quot.sound. [Proof](../research/claims/C020.md) · [Review](../reviews/descent.md)

## Calls that pass a function back to itself

[Saturation](FrontierResearch/Saturation.lean) simulates reductions outside substituted variable heads. [SpineDepth](FrontierResearch/SpineDepth.lean) reflects paths in products through substitution. [Diagonal](FrontierResearch/Diagonal.lean) proves the path condition for cycles in ordinary typing. [DiagonalTest](FrontierResearch/DiagonalTest.lean) rules out direct forwarding at normalizable types and checks four concrete examples. Of 23 new audit entries, five have no axioms, one uses only propext and 17 use propext and Quot.sound. [Proof](../research/claims/C021.md) · [Review](../reviews/spine-loop.md)

## Two readings of the same open domain

[Disjoint](FrontierResearch/Disjoint.lean) proves the full path when the open call and an instance give the same directions. [Slot](FrontierResearch/Slot.lean) derives this situation from the two ordinary calls for any number of parameters. [SlotTest](FrontierResearch/SlotTest.lean) checks a shorter self-call that succeeds and a matching length that fails. Two of the 22 new audit entries have no axioms, one uses propext alone and 19 use propext and Quot.sound. [Proof](../research/claims/C022.md) · [Review](../reviews/disjoint.md)

## Typing a concrete cycle

[TypeEquation](FrontierResearch/TypeEquation.lean) handles convertible domains in each mode. [Retraction](FrontierResearch/Retraction.lean) checks the open and concrete calls. [Feedback](FrontierResearch/Feedback.lean) proves equivalence with a uniform operator. [FeedbackTest](FrontierResearch/FeedbackTest.lean) inverts arbitrary typings, rejects all normalizable candidates and proves the exact postponement criterion for this cycle. Among 36 new audit entries, Feedback.polySorted and Feedback.atStar have no axioms and 34 use propext and Quot.sound. [Proof](../research/claims/C023.md) · [Review](../reviews/type-equation.md)

## One fixed specification and one internal contraction

[FiniteTable](FrontierResearch/FiniteTable.lean) extracts the rules of any individual proof and renames the needed sorts. [Universal](FrontierResearch/Universal.lean) contains Ω and its projection to one selected table. It reuses [Guard](FrontierResearch/Guard.lean) with more general permissions for mixed product rules. [Erasing](FrontierResearch/Erasing.lean) closes and reopens the context. [UniversalTest](FrontierResearch/UniversalTest.lean) proves the equivalences at every universe, states the classical contrapositive and checks the examples. The [audit breakdown](../reviews/universal-table.md#verification) covers 53 additional entries, including the dependence on classical equality for arbitrary sorts. [Proof](../research/claims/C024.md)

## The first argument of a constant function

[ConstantCall](FrontierResearch/ConstantCall.lean) contains the three criteria for arbitrary systems, with the root step, a surrounding sort-valued function, or an unused binder on a final judgment. [ConstantTable](FrontierResearch/ConstantTable.lean) restricts the root test and closed sample test to Ω. [ConstantTest](FrontierResearch/ConstantTest.lean) isolates a necessary strict mismatch and gives a typed case where the original assignment cannot be kept after contraction. [Proof](../research/claims/C025.md) · [Review and 42 new audit entries](../reviews/constant-call.md)

## Changing the sort of a type

[SortPaths](FrontierResearch/SortPaths.lean) bounds the pairs of sorts of convertible terms and excludes cycles with no starting pair. [SortTransfer](FrontierResearch/SortTransfer.lean) traces a failed change in D or R to an application and gives a sufficient condition on the signature. It extends the hypotheses of both reflection and the pointwise two-variable criterion. [SortPathTest](FrontierResearch/SortPathTest.lean) covers a nonfunctional partial system with a genuine failure at an application and a separate system satisfying EP but failing the condition. [Proof](../research/claims/C026.md) · [Review and 20 audit entries](../reviews/sort-paths.md)

## Moving a binder

[Thin](FrontierResearch/Thin.lean) removes an unused declaration from an R sorting. [MoveBinder](FrontierResearch/MoveBinder.lean) derives a sorting in a changed context from the two-variable test. [SortRepair](FrontierResearch/SortRepair.lean) uses induction on the target to restrict the remaining test to pairs involving applications. [SortRepairTest](FrontierResearch/SortRepairTest.lean) checks two different contexts, a necessary reduction and a dependent codomain. [Pointwise statement](../research/claims/C027.md) · [Review and 14 audit entries](../reviews/sort-repair.md)

## One typable product body

[ProductHead](FrontierResearch/ProductHead.lean) defines both tests and recovers a sorting after changing a binder. [HeadPair](FrontierResearch/HeadPair.lean) proves the two-variable test and both universal equivalences. [HeadTable](FrontierResearch/HeadTable.lean) reduces the universal question to either test in Ω. [HeadTest](FrontierResearch/HeadTest.lean) characterizes a possible refutation and checks the three examples. [Proof](../research/claims/C028.md) · [Review and 27 new audits](../reviews/product-head.md)

## Typability after one substitution

[WeakHead](FrontierResearch/WeakHead.lean) standardizes to a product and projects a head step across extra reductions. [SortPaths.commonDomain](FrontierResearch/SortPaths.lean#L86-L100) and [HeadCall](FrontierResearch/HeadCall.lean) keep further arguments typable even at unrelated result types. [RootSubst](FrontierResearch/RootSubst.lean) gives a substitution criterion and the exact quantifiers of failure. [HeadCallTest](FrontierResearch/HeadCallTest.lean) contains the controls. [Proof](../research/claims/C029.md) · [Review and 27 audits](../reviews/head-call.md)

## Substitution with partially reduced types

[TypeChange](FrontierResearch/TypeChange.lean) proves closure and projection for replacements by trees of products and sorts. [ChangeSubst](FrontierResearch/ChangeSubst.lean) preserves exact sortings and proves simultaneous substitution. [ChangeDomain](FrontierResearch/ChangeDomain.lean) applies this to actual calls and states the remaining test in Ω. [ChangeTest](FrontierResearch/ChangeTest.lean) checks two dependent calls and the obstruction from C011. [Proof](../research/claims/C030.md) · [Review and 36 audits](../reviews/binder-change.md)

## Context change without a product reduct

[SortWitness](FrontierResearch/SortWitness.lean) tracks the subject of two ordinary typings. [ResultTail](FrontierResearch/ResultTail.lean) changes the end of an assigned type, with exact recovery of the sort after further reduction. [NeutralSubst](FrontierResearch/NeutralSubst.lean) handles context change and arbitrary bodies. [NeutralCase](FrontierResearch/NeutralCase.lean) splits the remaining test and checks the failure conditions. [NeutralTest](FrontierResearch/NeutralTest.lean) gives controls. [Proof](../research/claims/C031.md) · [Review and 31 audits](../reviews/neutral-type.md)

## One contraction in a declaration

[ContextStep](FrontierResearch/ContextStep.lean) defines the three context tests. [ContextInput](FrontierResearch/ContextInput.lean) constructs the two declarations and application typings. [ContextForce](FrontierResearch/ContextForce.lean) extracts the original substitution and proves the universal equivalences, including the test on the application alone. [ContextTest](FrontierResearch/ContextTest.lean) verifies the strict example and final expansion. [Proof](../research/claims/C032.md) · [Review and 45 audits](../reviews/context-step.md)

## An odd walk of argument dependencies

[Alternating](FrontierResearch/Alternating.lean) defines the two classes using Spines. [Pivotal](FrontierResearch/Pivotal.lean) isolates a single argument and [OddWalk](FrontierResearch/OddWalk.lean) proves the exact graph criterion. [SortColour](FrontierResearch/SortColour.lean) verifies a sufficient condition on the rules. [ColourTest](FrontierResearch/ColourTest.lean) checks the multivalued cyclic system and the limits. [Proof](../research/claims/C033.md) · [Review and 36 audits](../reviews/alternating.md)

## Alternating product rules without an axiom condition

[TreeGap](FrontierResearch/TreeGap.lean) excludes product trees from every difference of the two classes. [ColourConflict](FrontierResearch/ColourConflict.lean) proves that a conflict of colours forces a tree when the products alternate. [RuleColour](FrontierResearch/RuleColour.lean) propagates one sort through a list and proves EP. [ColourConflictTest](FrontierResearch/ColourConflictTest.lean) checks two uses of a function type with opposite colours and the limit of the tree implication. [Proof](../research/claims/C034.md) · [Review and 18 audits](../reviews/tree-colour.md)

## Directed walks of opposite parity

[Maximal](FrontierResearch/Maximal.lean) proves the chain-union principle. [Interval](FrontierResearch/Interval.lean) applies it to the argument classes and [Directed](FrontierResearch/Directed.lean#L73-L120) gives the criterion with repeated forward walks. [DirectedTest](FrontierResearch/DirectedTest.lean) separates nonempty walks, directed returns and graph kernels. These are abstract controls. [Proof](../research/claims/C035.md) · [Review and 27 audits](../reviews/directed.md)

## Closed walks in the rules

[RuleRoute](FrontierResearch/RuleRoute.lean) counts domain steps modulo two. [Barrier](FrontierResearch/Barrier.lean) compares lists after substitution. [ConflictList](FrontierResearch/ConflictList.lean) excludes opposite parities at a gap. [LocalSign](FrontierResearch/LocalSign.lean) proves the finite case. [SignedRules](FrontierResearch/SignedRules.lean#L20-L73) gives the local and unrestricted-size versions and the rank corollary. [SignedTest](FrontierResearch/SignedTest.lean) checks a product with a variable child, both strictness examples and failure of the converse. [Proof](../research/claims/C036.md) · [Review and 35 audits](../reviews/signed-rules.md)

## Two lambdas and the later arguments

[GapTerm](FrontierResearch/GapTerm.lean) reflects lambda exposure through variable maps. [GapWalk](FrontierResearch/GapWalk.lean) moves both endpoints of every dependency. [FirstGap](FrontierResearch/FirstGap.lean#L71-L125) gives the equivalence using one pair and [GapTest](FrontierResearch/GapTest.lean) covers a moving binder, repeated arguments, identification of variables and a successful call. [Proof](../research/claims/C037.md) · [Review and 29 audits](../reviews/lambda-gap.md)

## Product comparisons

[TwinStream](FrontierResearch/TwinStream.lean) projects weak-head reductions onto a common reduct. Its separation proof descends in that finite term. [TwinTest](FrontierResearch/TwinTest.lean) checks two typed families, agreement on a finite test at every depth, refusal or acceptance of an identity and two false extensions of the criterion. [Proof](../research/claims/C038.md) · [Review and 21 audits](../reviews/twin-stream.md)

## Open head computations

[HeadFrame](FrontierResearch/HeadFrame.lean) proves a descent criterion for a repeated expression. It needs only ordinary typing of the endpoint and restricts substitutions to variables i or applications Gᵢ i. [CastHead](FrontierResearch/CastHead.lean) tests equality transport, a terminating instance and two false extensions. [Proof](../research/claims/C039.md) · [Review and 15 audits](../reviews/cast-head.md)

## Direct calls

[Demand](FrontierResearch/Demand.lean) records the first product of each annotation demanded by a direct call and proves stability under raw substitution by terms with records. [DirectDemand](FrontierResearch/DirectDemand.lean) constructs a record from ordinary typing and proves accessibility and absence of infinite paths. [DemandTest](FrontierResearch/DemandTest.lean) checks a nested occurrence, an infinite sequence of identity bodies and the failure under an extra reduction after an untyped substitution. [Argument](../research/claims/C040.md) · [Review and 20 audits](../reviews/direct-demand.md)

## Odd walks at particular sorts

[Component.obstruction](FrontierResearch/Component.lean#L41-L50) locates a necessary condition in every finite supporting table. [Component.postponement](FrontierResearch/Component.lean#L68-L75) proves historical EP for every specification avoiding it. [RigidList.transfer](FrontierResearch/RigidList.lean#L115-L146) compares the argument lists after ordinary typed substitutions that preserve specified variables. [ComponentTest](FrontierResearch/ComponentTest.lean) checks a strict last expansion and the limits at type arguments. [Statement and proof](../research/claims/C041.md).

## Domains before substitution

[NeutralImage](FrontierResearch/NeutralImage.lean) reflects a lambda and locates a product after simultaneous substitution. [FreshSpine](FrontierResearch/FreshSpine.lean#L119-L178) proves the restriction on both kinds of argument classes. [FreshDomain](FrontierResearch/FreshDomain.lean) proves conversion invariance and agreement at ΠX:t.X with optional independent nonproduct domains. [FreshTest](FrontierResearch/FreshTest.lean) exhibits a longer list, a new contraction, both kinds of obstruction and their limits. [Proof and scope](../research/claims/C042.md) · [Review and 27 audits](../reviews/fresh-spine.md)

## Substitution and changes of declaration

[BareResult](FrontierResearch/BareResult.lean) types lambda-free subjects and defines the condition on all finite lists. [ResultFamily](FrontierResearch/ResultFamily.lean) carries a change under products and into applications. [FamilySubst](FrontierResearch/FamilySubst.lean#L40-L102) proves simultaneous substitution and the two main consequences. [FamilyRoute](FrontierResearch/FamilyRoute.lean) supplies the sort and arrow conditions and the exact remaining tests. [FamilyTest](FrontierResearch/FamilyTest.lean) checks positive and negative examples. [Proof and scope](../research/claims/C043.md) · [Review and 37 audits](../reviews/result-family.md)

## One independent function argument

[WrapGap](FrontierResearch/WrapGap.lean) treats any finite list of independent domains with class agreement. [WrapTransfer](FrontierResearch/WrapTransfer.lean#L276-L305) turns a failed list at a lambda-free type with R-sorted endpoints into a gap at one displayed term. [WrapSort](FrontierResearch/WrapSort.lean) recovers the endpoints for inert sorts. [WrapTable](FrontierResearch/WrapTable.lean#L183-L199) gives the exact equivalence with Q034. [WrapTest](FrontierResearch/WrapTest.lean) checks System F and two controls. [Proof and scope](../research/claims/C044.md) · [Resolved test](../research/questions/Q042.md) · [Review and 31 audits](../reviews/wrap-gap.md)

## Odd walks and reachable applications

[The exact theorem](FrontierResearch/InertModel/Quiet.lean#L72-L77) applies to all specifications in which no odd closed walk reaches an active sort. The [worked example](FrontierResearch/InertModel/Example.lean#L56-L105) has two sorts for one type and needs the final expansion. [The corollary](FrontierResearch/InertModel.lean#L6-L10) settles Q042.

Start with [values and candidates](FrontierResearch/InertModel/Candidate.lean), [substitution](FrontierResearch/InertModel/Eval.lean), [worlds](FrontierResearch/InertModel/World.lean) and the [two-argument test](FrontierResearch/InertModel/Relation.lean). The [comparison](FrontierResearch/InertModel/Compare.lean) and [parity proof](FrontierResearch/InertModel/Fixed.lean) give a fixed point. [Application](FrontierResearch/InertModel/Apply.lean) and [introduction](FrontierResearch/InertModel/Intro.lean) lead to the [induction and repair](FrontierResearch/InertModel/Fundamental.lean). [Ordinary proof](../research/claims/C045.md) · [Readings and 106 audits](../reviews/inert-model.md)

### Active sorts without product results

[Leaf](FrontierResearch/InertModel/Leaf.lean) compares tests before and after reduction for every actual subject. [Quiet](FrontierResearch/InertModel/Quiet.lean#L24-L58) proves the stronger rule criterion and its version on all finite supports. [LeafTest](FrontierResearch/InertModel/LeafTest.lean#L24-L66) separates it from the older one. [Proof](../research/claims/C048.md) · [Review and 28 more audits](../reviews/leaf.md)

## Two first-round handoffs

[WrappedCalls](FrontierResearch/WrappedCalls.lean) imports the conditional descent proof, quantitative bound and the typed loop. [C046](../research/claims/C046.md) distinguishes matching and unrestricted annotations. [Review of 78 declarations](../reviews/wrapped-calls.md).

[PairWitness](FrontierResearch/PairWitness.lean) imports the finite equivalence, conditional witness construction, size bound, iteration results and controls. [C047](../research/claims/C047.md) concerns one assigned type of five syntax nodes. [Review of 46 new declarations and six earlier controls](../reviews/pair-witness.md).

For the [combined run](../reviews/replay-once.md#end-to-end-result), the kernel and inventory passed. A separate [diagnostic](../experiments/records/E001.md) now returns UNKNOWN. The reproduction receipt distinguishes the formal gate from this inconclusive search.

## Failure at a sort on every reduct

[PairedSort](FrontierResearch/PairedSort.lean#L161-L185) compares two ordinary representatives under D-typed substitutions into R-valid contexts. [PairedSortTest](FrontierResearch/PairedSortTest.lean#L34-L71) separates absence on the original syntax from absence on every reduct. [C049](../research/claims/C049.md) · [Review](../reviews/paired-sort.md)

[PairedFit](FrontierResearch/PairedFit.lean#L9-L31) uses the result to give the two-variable equivalence in the same specification under a weaker condition. [Seven-sort example](FrontierResearch/PairedFit.lean#L34-L100) · [C050](../research/claims/C050.md) · [Audit and replay](../reviews/paired-fit.md#combined-check)

## A normal domain in an auxiliary declaration

[NormalDomain](FrontierResearch/NormalDomain.lean#L53-L118) transfers every R sort of a new lambda-free domain to the original one. [Criterion](FrontierResearch/NormalDomain.lean#L182-L224) allows the C050 fallback or two supporting rules with an axiom. [DomainTable](FrontierResearch/DomainTable.lean#L81-L123) proves the four pointwise equivalences under a column condition and checks it in the C047 extensions. [Controls](FrontierResearch/DomainTest.lean) · [C051](../research/claims/C051.md) · [Review](../reviews/normal-domain.md)

## Three nodes over a varying declaration

[Early.termCriterion](FrontierResearch/ExtraArgument/Early/Short.lean#L91-L97) and [Fixed.sharpCriterion](FrontierResearch/ExtraArgument/Fixed/Sharp.lean#L115-L135) give equivalent tests of universal historical EP. The normal subject uses r and a variable. The seven-node product uses a tagged sort. [Context positions](FrontierResearch/ExtraArgument/Fixed/Position.lean) preserve separate existence judgments. The [three-symbol restriction](FrontierResearch/ExtraArgument/Fixed/Three.lean#L118-L150) has a different lower bound. These results do not prove any failure.

[LocalFork.extended](FrontierResearch/LocalFork.lean) handles the full C047 extension. [InertInput.criterion](FrontierResearch/InertInput.lean#L158-L164) drops the extra second-input condition by carrying unconsumed arguments under a binder. For the other investigations see [the integrated release and commands](../reviews/parallel-integration.md). The root imports every checked module and [AxiomAudit.lean](AxiomAudit.lean) checks the declarations against [the exact lists](audit.json).

## One declaration and closed products

[Singleton](FrontierResearch/Singleton.lean) adds exactly two sorts to Θ and proves reflection after reducing dependent declarations. [SingletonTest](FrontierResearch/SingletonTest.lean#L144-L162) proves four equivalences to historical EP over arbitrary specifications. The fixed normal subject is tested under x:X, with ∅ ⊢R X:a. The closed abstraction test binds x as well. The two product tests distinguish finding any suitable reduct from typing the given common reduct. [Controls](FrontierResearch/SingletonControl.lean) · [Hypotheses and audit](../reviews/singleton.md)

## The outer product rules

[Split](FrontierResearch/OuterRules.lean#L63-L78) compares the outer formations in any dependent context. [Products at q](FrontierResearch/OuterRulesProduct.lean#L88-L116) allow an arbitrary R typing of the reduct. [Necessary conditions](FrontierResearch/OuterRulesRoot.lean#L101-L127) concern a failure in the e against q case. [Controls](FrontierResearch/OuterRulesControl.lean) · [Review](../reviews/outer-rules.md)

## The closed identity call

[Terms](FrontierResearch/ClosedIdentity.lean#L12-L51) · [Every reduct](FrontierResearch/ClosedIdentityResidual.lean#L15-L79) · [Projection](FrontierResearch/ClosedIdentityProjection.lean) · [All three equivalences](FrontierResearch/ClosedIdentityTest.lean#L62-L69) · [Input inversion](FrontierResearch/ClosedIdentityInput.lean#L17-L105) · [Controls](FrontierResearch/ClosedIdentityControl.lean) · [Review](../reviews/closed-identity.md)

Q adds just (a,a,a) to P. It checks a closed application to the identity, with no restriction on the two type annotations in the general test. A b-sorted reduct of X is necessary and sufficient after the first root step on an R-typed call. The proof projects the special packed inputs back to Θ.

## Sort b and closed pairs

[Comparison](FrontierResearch/SameSubject.lean) keeps every product domain in the R assignment. [Product cases](FrontierResearch/SameSubjectProduct.lean) and [generation](FrontierResearch/SameSubjectTest.lean#L30-L85) show that an arbitrary R typing and an ordinary b sorting of the same subject give an R sorting at b in Q. [Common reduct criteria](FrontierResearch/SameSubjectPairs.lean) give three universal equivalences. Intermediate subjects on the raw paths need no R typing. [Controls](FrontierResearch/SameSubjectControl.lean) · [Review](../reviews/same-subject.md)

## Three typed corners

[Raw paths and reopening](FrontierResearch/TypedDiamond.lean) preserve the condition on all common reducts through dependent products. [Four tests](FrontierResearch/TypedDiamondTest.lean#L10-L34) and [equivalences](FrontierResearch/TypedDiamondTest.lean#L85-L108) use the fixed Ω of the direct-call theorem. [Controls](FrontierResearch/TypedDiamondControl.lean) · [Review](../reviews/typed-diamond.md)

## Disjoint contractions

[Square and exact variable typings](FrontierResearch/DisjointProduct.lean#L21-L65) · [Universal test](FrontierResearch/DisjointProductTest.lean#L49-L91) · [Extraction and reconstruction](FrontierResearch/DisjointProductPoint.lean#L31-L70) · [Only the two side typings](FrontierResearch/DisjointProductSides.lean#L49-L63) · [Inhabited example and mismatch](FrontierResearch/DisjointProductControl.lean) · [Review](../reviews/disjoint-products.md)

The universal criterion uses the direct-call theorem. The local reconstruction uses only the particular form of the products and the sort rules of Ω. The proof gives no corresponding result for arbitrary squares.

## Five nodes

[Call and formation](FrontierResearch/SortArgument.lean) · [Principal assignment and dependent criterion](FrontierResearch/SortArgumentProduct.lean#L14-L81) · [Product sufficiency and nondependent converse](FrontierResearch/SortArgumentProduct.lean#L82-L115) · [Restricted calls](FrontierResearch/SortArgumentTest.lean) · [Syntax and exact final step](FrontierResearch/SortArgumentSize.lean#L131-L169) · [Two fixed tests and sharp bound](FrontierResearch/SortArgumentFixed.lean#L32-L66) · [Controls](FrontierResearch/SortArgumentControl.lean) · [Review](../reviews/sort-argument.md)

The result for Ω uses the fresh sort. The result for the one-sort system does not imply the universal criterion by itself. The lower bound counts the subject in an R-valid context and asks for any R type.

## Deferred sorting and seven nodes

[Ordinary maps](FrontierResearch/DeferredSort.lean) · [Substitution](FrontierResearch/DeferredSortSubst.lean) · [Terminal test](FrontierResearch/DeferredSortTest.lean) · [Strict example](FrontierResearch/DeferredSortControl.lean)

[Identity step](FrontierResearch/NormalIdentity.lean) · [Conditional lower bound](FrontierResearch/NormalIdentitySharp.lean) · [Mismatch](FrontierResearch/NormalIdentityControl.lean) · [Unique assignment](FrontierResearch/NormalPair.lean) · [Two-variable equivalences](FrontierResearch/NormalPairTest.lean) · [Strict join](FrontierResearch/NormalPairControl.lean)

[Exact bare substitution](FrontierResearch/BareStop.lean) · [Why safety costs full EP](FrontierResearch/BareStopTest.lean) · [Combined checks](../reviews/seven-checks.md)

The seven-node bound applies to ordinary sortings in R-valid contexts under Reforms. It applies to R application assignments by ordinary correctness. The matching witness in ★ is conditional on failure of EP there.

## One surviving argument

[Erased applications](FrontierResearch/MarkedStopHide.lean) · [Raw projection](FrontierResearch/MarkedStop.lean#L233-L251) · [Occurrence typing](FrontierResearch/MarkedStopRead.lean) · [Domains](FrontierResearch/MarkedStopDomain.lean) · [Assignment changes](FrontierResearch/MarkedStopTail.lean) · [Substitution and context](FrontierResearch/MarkedStopSubst.lean#L104-L126) · [Controls](FrontierResearch/MarkedStopControl.lean) · [Review](../reviews/marked-stop.md)

The projection needs no typing hypothesis. The two typing conclusions assume `End P C`. They leave [Q041](../research/questions/Q041.md) open when the marked argument is itself applied in the final result.

## Normal lambda arguments

[Repeated parameters](FrontierResearch/NormalReturnCofinal.lean) · [Identities at chains](FrontierResearch/NormalReturnChainCofinal.lean) · [Restricted failure criteria](FrontierResearch/NormalReturnCriterion.lean) · [Review and controls](../reviews/normal-returns.md)

Both sufficient tests preserve cofinal sorting after substitution in an arbitrary specification. They do not decide the remaining normal application or either case without a normal form.

## One normal call and fixed subjects

[Normal product](FrontierResearch/NormalTelescopeCriterion.lean) · [Normal representatives](FrontierResearch/NormalTelescopeRepresentation.lean) · [Specialization and fixed subjects](FrontierResearch/NormalTelescopeSubstitution.lean) · [Necessary obstruction and control](FrontierResearch/NormalTelescopeControl.lean)

[Section 1 of C088](../research/claims/C088.md#1-a-normal-call) constructs a normal lambda argument and a closed normal product. The three tests Good, Test and Family each suffice for universal EP in the specified extension Ω⁺. They also suffice separately for one-sort EP in ★. [C089](../research/claims/C089.md) asks for a sorted reduct under normal substitutions at convertible assignments. It suffices to test preservation of the same five- or seven-node subject between the source and target contexts. The length bounds apply to the normal application and the two fixed-subject tests. The equivalences leave open whether any test fails.

## Removing the oldest parameter

[C090](../research/claims/C090.md) · [Higher-order arguments](FrontierResearch/SupplyReturnCofinal.lean) · [Last argument unrestricted](FrontierResearch/SupplyReturnTelescope.lean) · [Mixed assignments](FrontierResearch/SupplyReturnMixedTyping.lean) · [First missed lookup](FrontierResearch/SupplyReturnGap.lean) · [Closed case](FrontierResearch/SupplyReturnCriterion.lean) · [Five and Seven](FrontierResearch/SupplyReturnReduction.lean) · [Sorted instance](FrontierResearch/SupplyReturnSorted.lean) · [Review](../reviews/supply-returns.md)

The independent-arrow argument gives a normal reduct at the original sort when all arguments are allowed and the two sort rules of C088 hold with e:e. The mixed assignment argument works in any specification and preserves the sort after one complete development. The remaining tests in Ω⁺ and ★ retain every lower bound on the length of the target. [A checked success](FrontierResearch/SupplyReturnResidual.lean) meets all the remaining hypotheses of Five at lower bound zero.

## Dependent applications

[C091](../research/claims/C091.md) · [Convertible assignments](FrontierResearch/DependentTransport.lean) · [Derivation paths](FrontierResearch/DependentTransportTyping.lean) · [Syntax induction](FrontierResearch/DependentTransportNormalize.lean) · [First declaration](FrontierResearch/DependentTransportFirst.lean) · [Returned type](FrontierResearch/DependentTransportReturn.lean) · [Equivalences](FrontierResearch/DependentTransportCriterion.lean) · [Review](../reviews/dependent-transport.md)

The new restriction excludes [the last C090 control](FrontierResearch/DependentTransportControl.lean). A blocked abstraction on a derivation path refutes historical EP. Failure to normalize at a call in the syntax walk is only necessary for the fixed tests to fail. The raw return is R-sorted and might lack a normal form.

## One closed argument

[C092](../research/claims/C092.md) · [Reopen products](FrontierResearch/ClosedReturn.lean) · [Closed application](FrontierResearch/ClosedReturnCall.lean) · [One fixed identity](FrontierResearch/ClosedReturnFixed.lean) · [Seven nodes](FrontierResearch/ClosedReturnSuffix.lean) · [Unbounded suffix](FrontierResearch/ClosedReturnLong.lean) · [Review](../reviews/closed-returns.md)

The closed test uses the same normal polymorphic identity in every application. The more restrictive form preserves the original sort through five complete developments. Requiring some R sort after every later development is equivalent to universal EP in Ω⁺ and separately to EP in ★.

## Changing assignments

[C093](../research/claims/C093.md) · [Substitution](FrontierResearch/DependentDomainTransfer.lean) · [First gap](FrontierResearch/DependentDomainGap.lean) · [Alternatives](FrontierResearch/DependentDomainFrontier.lean) · [Round six](FrontierResearch/DependentDomainSix.lean) · [Nonnormalizing example](FrontierResearch/DependentDomainControl.lean) · [Review](../reviews/dependent-domains.md)

A replacement can occur anywhere in a dependent type. A changed piece can expose an independent arrow whose result supports the same operation again. There is no length bound. Loss of the original sort at round six of the restricted identity test requires a mismatch outside this class at the second argument.

## Round six and normal judgments

[C103](../research/claims/C103.md) · [Copy](FrontierResearch/PrincipalSupply.lean) · [Checker](FrontierResearch/PrincipalSupplyTag.lean) · [Induction](FrontierResearch/PrincipalSupplyNormal.lean) · [Equivalences](FrontierResearch/PrincipalSupplyCriterion.lean) · [Weak normalization](FrontierResearch/PrincipalSupplyFinal.lean) · [Review](../reviews/principal-supply.md)

C100's sixth round suffices to test all normal judgments. If it always succeeds, a permanently lost C092 test cannot have a normal form.

## Several sort arguments

[C102](../research/claims/C102.md) · [Prefix](FrontierResearch/SortInputs.lean) · [Assignment changes](FrontierResearch/SortInputsEnd.lean) · [Cofinality](FrontierResearch/SortInputsCofinal.lean) · [Fixed tests](FrontierResearch/SortInputsFixed.lean) · [Example](FrontierResearch/SortInputsExample.lean) · [Review](../reviews/sort-inputs.md)

An arbitrary dependent result can follow a sequence of literal domains. The polymorphic identity still escapes because the second domain is a variable.

## A dependent last application

[C101](../research/claims/C101.md) · [Non-lambda](FrontierResearch/LastCall.lean) · [Typing](FrontierResearch/LastCallTyping.lean) · [Cofinality](FrontierResearch/LastCallCofinal.lean) · [Telescope](FrontierResearch/LastCallNormal.lean) · [Strictness](FrontierResearch/LastCallControl.lean) · [Boundary](FrontierResearch/LastCallBoundary.lean) · [Review](../reviews/last-call.md)

The new final product can have any normal nonproduct domain and generic codomain. The latter may expose products after substitution. In particular the identity at Πz:e.z works.

## Two supplied identities

[C100](../research/claims/C100.md) · [Normal input](FrontierResearch/TwoActualSuffix.lean) · [Sixth round](FrontierResearch/TwoActualSix.lean) · [Inversion](FrontierResearch/TwoActualRead.lean) · [Restoration](FrontierResearch/TwoActualWrite.lean) · [Shift](FrontierResearch/TwoActualGap.lean) · [Equivalences](FrontierResearch/TwoActualFinal.lean) · [Iteration](FrontierResearch/TwoActualIterate.lean) · [Review](../reviews/two-actuals.md)

On this family round six tests ClosedSpecializes. All later rounds together still test historical EP. Failure of EP would allow an arbitrarily long prescribed initial segment of successes followed by permanent loss, with a variable witness.

## Applied arguments at an isolated sort

[C099](../research/claims/C099.md) · [Incompatible assignments](FrontierResearch/FreshApplied.lean) · [Backwards projection](FrontierResearch/FreshAppliedBackward.lean) · [Formation](FrontierResearch/FreshAppliedFormation.lean) · [Transport](FrontierResearch/FreshAppliedUse.lean) · [Ω⁺ and controls](FrontierResearch/FreshAppliedFinal.lean) · [Review](../reviews/fresh-applied.md)

At the fresh e of Ω⁺ this gives the same two conclusions for Πz:e → e.h (z e) as in ★ below. The two-sort control refutes an intermediate domain comparison when isolation is dropped.

## An applied argument in the dependent result

[C098](../research/claims/C098.md) · [Cuts](FrontierResearch/AppliedHole.lean) · [Typing](FrontierResearch/AppliedHoleTyping.lean) · [Mark](FrontierResearch/AppliedHoleMark.lean) · [Unrestricted expansions](FrontierResearch/AppliedHoleTest.lean) · [Separation and reflection](FrontierResearch/AppliedHoleFinal.lean) · [Review](../reviews/applied-hole.md)

The ★ proof covers an arbitrary expansion of Πz:★ → ★.h (z ★). It compares b with λ_:★.b ★. A version for a fixed R-sorted argument o also requires that o have no product reduct and that the family endpoint be sorted and reachable on the actual side.

## Dependent results with one visible argument

[C097](../research/claims/C097.md) · [Projection](FrontierResearch/VisibleArgumentProject.lean) · [Substitution](FrontierResearch/VisibleArgumentUse.lean) · [Position](FrontierResearch/VisibleArgumentLocate.lean) · [Witness](FrontierResearch/VisibleArgumentWitness.lean) · [Separation](FrontierResearch/VisibleArgumentControl.lean) · [Review](../reviews/visible-argument.md)

A variable head can receive the bound parameter as a whole argument and apply it elsewhere in the result. The substitution theorem uses firmness, determinacy and either a normal domain or a lambda-free result. It excludes a class of failures at a specific position in a specialized C089 spine.

## One development of an identity call or product

[C096](../research/claims/C096.md) · [All assignments](FrontierResearch/ActualIdentitySpine.lean) · [Substitution](FrontierResearch/ActualIdentityPlug.lean) · [Forced steps](FrontierResearch/ActualIdentityRoute.lean) · [Restoration](FrontierResearch/ActualIdentityRecover.lean) · [Both tests](FrontierResearch/ActualIdentityFinal.lean) · [Review](../reviews/actual-identity.md)

Each of OnCall and OnProduct tests historical EP. Exact supplies the same witness for both failures and keeps an arbitrary strict lower bound on the local context. No witness is asserted to exist.

## Changing one sorted declaration

[C095](../research/claims/C095.md) · [Seven and the length bound](FrontierResearch/SingleChangeCriterion.lean) · [Selector](FrontierResearch/SingleChangeSelector.lean) · [Closed criterion](FrontierResearch/SingleChangeFinal.lean) · [Review](../reviews/single-change.md)

A single variable can witness loss of every sort on every reduct of the codomain. In the closed criterion both declarations have the same normal domain. The closed normal inhabitant has the new declaration by introduction. The test leaves the variable in place.

## Following open codomains

[C094](../research/claims/C094.md) · [Generic loss](FrontierResearch/DependentSpineLoss.lean) · [Extended finite record](FrontierResearch/DependentSpineBuild.lean) · [Inference](FrontierResearch/DependentSpineInfer.lean) · [Iteration](FrontierResearch/DependentSpineChain.lean) · [Identity test](FrontierResearch/DependentSpineIdentity.lean) · [Review](../reviews/dependent-spines.md)

No normal form is needed to follow a failure through further requests. An application step gives permanent loss of every sort in the generic codomain. A rule step gives permanent loss at a specified sort. Functionality or total product availability excludes the latter.

[C104](../research/claims/C104.md) · [Pointwise test](FrontierResearch/NormalLossCriterion.lean) · [Change the last domain](FrontierResearch/NormalLossRecast.lean) · [Prescribed first loss](FrontierResearch/NormalLossDelay.lean) · [Long tests](FrontierResearch/NormalLossFinal.lean) · [Review](../reviews/normal-loss.md)

## Polymorphic arrow trees

[C105](../research/claims/C105.md) · [Projection](FrontierResearch/PolyReturnProject.lean) · [Multiple parameters](FrontierResearch/PolyReturnWatch.lean) · [Substitution](FrontierResearch/PolyReturnUse.lean) · [Last argument](FrontierResearch/PolyReturnBoundary.lean) · [Round six](FrontierResearch/PolyReturnSix.lean) · [Separation](FrontierResearch/PolyReturnControl.lean) · [Review](../reviews/poly-return.md)

At an isolated sort e with the mixed rules, apply Tree.family and Tree.normal to transport through any two expansions of a closed tree. The finite tree grammar allows arbitrary nesting of ΠX:e and independent arrows. The more general Scheme.arrow has a separate sorting premise. Raw substitution does not decide cofinal sorting.

## Fixed predicate application

[C106](../research/claims/C106.md) · [Types](FrontierResearch/FixedPredicate.lean) · [Tracking](FrontierResearch/FixedPredicateTrack.lean) · [Unary identity](FrontierResearch/FixedPredicateOnce.lean) · [Tests](FrontierResearch/FixedPredicateTests.lean) · [Normal forms](FrontierResearch/FixedPredicateFinal.lean) · [Review](../reviews/fixed-predicate.md)

The fields of FixedPredicate.universal and FixedPredicate.single are individual equivalences. The first declaration change uses the fixed order X,F,x. The monoSupply and monoCall fields use the same unary identity at J, with requested type J → J′.

## Comparison at one closed predicate

[C107](../research/claims/C107.md) · [Pair](FrontierResearch/PredicateBinderCompare.lean) · [Normal input](FrontierResearch/PredicateBinderBoundary.lean) · [Pointwise result](FrontierResearch/PredicateBinderExact.lean) · [Tests](FrontierResearch/PredicateBinderTests.lean) · [Restrictions](FrontierResearch/PredicateBinderFinal.lean) · [Review](../reviews/predicate-binder.md)

Use PredicateBinder.universal or single for all predicates, normalTests or weakTests for Six. In PairData the second path must be weak-head. The comparison asks for some sorted reduct of the exposed return.

## Occurrences in the comparison

[C108](../research/claims/C108.md) · [Projection](FrontierResearch/PredicateUse.lean) · [Structural check](FrontierResearch/PredicateUseCover.lean) · [One occurrence](FrontierResearch/PredicateUseLinear.lean) · [Two occurrences](FrontierResearch/PredicateUseSharp.lean) · [One redex](FrontierResearch/PredicateUseShare.lean) · [Review](../reviews/predicate-use.md)

PredicateUse.oneUse handles normal predicates. PredicateUse.necessary instead exposes the outer lambda of an arbitrary failing predicate. Its count is on that body before supplying the operator.

## Upper lambdas without later arguments

[C109](../research/claims/C109.md) · [Expansion](FrontierResearch/UpperCallExpansion.lean) · [Application induction](FrontierResearch/UpperCallFront.lean) · [Tester](FrontierResearch/UpperCallTester.lean) · [Exact typing](FrontierResearch/UpperCallReady.lean) · [Projection](FrontierResearch/UpperCallLoss.lean) · [Tests](FrontierResearch/UpperCallFinal.lean) · [Review](../reviews/upper-call.md)

UpperCall.criterion assumes mixed rules. Its three fields compare failure of EP with the specific tester, a direct literal result and the general empty test of Q035. Use UpperCall.universal for Ω⁺ and UpperCall.single for ★.

## Predicate head evaluation and a single annotation change

[C110](../research/claims/C110.md) · [Head alternatives](FrontierResearch/PredicateHeadDemand.lean) · [Duplication](FrontierResearch/PredicateHeadDuplicate.lean) · [Two positions](FrontierResearch/PredicateHeadFork.lean) · [Delayed loss](FrontierResearch/PredicateHeadShift.lean) · [Tests](FrontierResearch/PredicateHeadTests.lean) · [Review](../reviews/predicate-head.md)

PredicateHead.full and star compare each of ShiftTest and BeforeTest separately with EP. Use universal and single for the exact C096 shape at an arbitrary lower bound on local length. SoundBelow allows any assignment at a further reduct of each predicate reduct.

## Dependent arguments and loss within one development

[C111](../research/claims/C111.md) · [Families](FrontierResearch/DependentReadRecord.lean) · [Parallel preservation](FrontierResearch/DependentReadPreserve.lean) · [All rounds](FrontierResearch/DependentReadHandles.lean) · [First losses](FrontierResearch/DependentReadLate.lean) · [Review](../reviews/dependent-read.md)

DependentRead.universal and single use the two-identity sample of C100. An Event records a contraction with the given annotation under its actual binders. Allows ranges over arbitrary substitutions. Neither a failure of Allows nor an isolated redex establishes loss.

## Failed comparisons at actual arguments

[C112](../research/claims/C112.md) · [Comparison](FrontierResearch/ResidualCallChallenge.lean) · [Conditional transport](FrontierResearch/ResidualCallCarry.lean) · [Failed call](FrontierResearch/ResidualCallFailure.lean) · [Delayed test](FrontierResearch/ResidualCallLate.lean) · [Review](../reviews/residual-call.md)

ResidualCall.redex works in any PTS. ResidualCall.universal and single keep C100's exact sample. The path in Block.defeat ends at loss of the specified sort. The redex instance can use an ordinary substitution and further reductions. No unconditional example of Block on convertible assignments is known here.

## An interior binder and single-step loss

[C113](../research/claims/C113.md) · [Switch](FrontierResearch/DomainDescentStep.lean) · [Exclusion](FrontierResearch/DomainDescentClosed.lean) · [Interior slot](FrontierResearch/DomainDescentSplit.lean) · [Equivalences](FrontierResearch/DomainDescentFinal.lean) · [Review](../reviews/domain-descent.md)

DomainDescent.universal and star retain the entire C096 Exact sample. The shorter universalTest and starTest require only a normal R-valid telescope sorting seven and the indicated Split. The failing instance uses an ordinary prefix substitution. The new loss is at the literal contractum. It need not be permanent.

## Permanent loss with the original supply

[C114](../research/claims/C114.md) · [Reapplication](FrontierResearch/InteriorSupplyTransport.lean) · [Slot](FrontierResearch/InteriorSupplySame.lean) · [All prefixes](FrontierResearch/InteriorSupplyFrontier.lean) · [Equivalences](FrontierResearch/InteriorSupplyFinal.lean) · [Review](../reviews/interior-supply.md)

InteriorSupply.cross takes the C096 crossing, target and original supply. The selected position supports C113's origin and C097's obstruction. NoPrefix excludes every R-typed reduct after any initial segment of the remaining arguments, including the bare case. InteriorSupply.universal and star retain the length bound. Their shorter Test versions need only one surviving redex and the losses.

## Penultimate crossing

[C115](../research/claims/C115.md) · [Open body](FrontierResearch/PenultimateOpen.lean) · [Unique return](FrontierResearch/PenultimateUnique.lean) · [Enlarged input](FrontierResearch/PenultimateStep.lean) · [Tests](FrontierResearch/PenultimateFinal.lean) · [Review](../reviews/penultimate.md)

Penultimate.raise constructs a new seven-node seed and C114 frontier at the penultimate variable. The lifted target has two more declarations. The variable call in the target before adding the checker has exactly one R assignment. Its return is a weakening of the original seven-node failure. The common product itself would have no R sort.

## Three inputs to the polymorphic identity

[C116](../research/claims/C116.md) · [Arity](FrontierResearch/ThreeInputsBoundary.lean) · [Normal product](FrontierResearch/ThreeInputsVia.lean) · [Single contraction](FrontierResearch/ThreeInputsJump.lean) · [Tests](FrontierResearch/ThreeInputsFinal.lean) · [Review](../reviews/three-inputs.md)

ThreeInputs.testsUniversal and testsStar each give three equivalences. The first two test a normal open predicate. Direct and Via produce actual C085 case-3 calls in one more binder. One tests a root contraction with a variable actual. Its annotation can be reducible.

## Keeping the older variables fixed

[C117](../research/claims/C117.md) · [Levels](FrontierResearch/RigidPrefix.lean) · [Repair](FrontierResearch/RigidPrefixRepair.lean) · [Growth](FrontierResearch/RigidPrefixGrowth.lean) · [Survivors](FrontierResearch/RigidPrefixBoundary.lean) · [Weak head loss](FrontierResearch/RigidPrefixFinal.lean) · [Review](../reviews/rigid-prefix.md)

RigidPrefix.Flat.subject permits open annotations independent of intervening binders. RigidPrefix.retained starts a descent at each permanent C114 survivor. RigidPrefix.located separately finds an immediate loss at a literal stage of the C116 construction. The local maps preserve the original indices up to shifts. The testing contexts may change.
