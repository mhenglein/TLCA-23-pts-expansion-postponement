# Current state

**Historical EP remains open in general.** [Latest PDF](output/pdf/finite-plans.pdf) · [LaTeX](paper/finite-plans.tex) · [Review](reviews/finite-plans.md) · [Five-node body](output/pdf/sorted-body.pdf) · [LaTeX](paper/sorted-body.tex) · [Review](reviews/sorted-body.md) · [Tracked applications](output/pdf/tracked-applications.pdf) · [LaTeX](paper/tracked-applications.tex) · [Review](reviews/tracked-applications.md) · [Reduced argument](output/pdf/reduced-argument.pdf) · [LaTeX](paper/reduced-argument.tex) · [Review](reviews/reduced-argument.md) · [Two contraction rules](output/pdf/retained-arguments.pdf) · [LaTeX](paper/retained-arguments.tex) · [Review](reviews/retained-arguments.md) · [One surviving argument](output/pdf/one-survivor.pdf) · [LaTeX](paper/one-survivor.tex) · [Review](reviews/one-survivor.md) · [Seven nodes](output/pdf/seven-nodes.pdf) · [LaTeX](paper/seven-nodes.tex) · [Review](reviews/seven-nodes.md) · [Five nodes](output/pdf/five-nodes.pdf) · [LaTeX](paper/five-nodes.tex) · [Review](reviews/five-nodes.md) · [Three typed corners](output/pdf/three-corners.pdf) · [Source](paper/three-corners.tex) · [Checks](reviews/three-corners.md) · [Closed identity](output/pdf/closed-identity.pdf)

[C117](research/claims/C117.md) preserves the original free variables in the domain descent. At arbitrarily late links an uncovered argument must enter through the local substitution or an internal beta step. Can internal steps alone sustain a failed comparison? [Lean](formal/FrontierResearch/RigidPrefixGrowth.lean) · [Review](reviews/rigid-prefix.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C116](research/claims/C116.md) fixes the head declaration, lambda argument and first two inputs in a normal call. Two inputs alone keep the endpoint sort. The third can be a normal open predicate q. Can q applied to the fixed operator r reach seven without any R typing there? [Lean](formal/FrontierResearch/ThreeInputsTests.lean) · [Review](reviews/three-inputs.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C115](research/claims/C115.md) forces the penultimate position in a new input. The call is R-typed without reducing the annotation or body. A unique normal return lacks all R typings in a failure. The only younger checker already has an R sort. Can we prescribe a normal lambda argument and reach a fixed normal term in one contraction? [Lean](formal/FrontierResearch/PenultimateStep.lean) · [Review](reviews/penultimate.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C114](research/claims/C114.md) keeps the exact interior slot and the original supply. No reduct of the contractum can be R-typed at any prefix of the remaining arguments. Before contraction a typable retained reduct exists. Can the younger declarations reduce together after replacing the selected declaration by an assignment of its actual? [Lean](formal/FrontierResearch/InteriorSupplyFrontier.lean) · [Review](reviews/interior-supply.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C113](research/claims/C113.md) isolates a single R-typed call from an interior binder of C096's original normal telescope. The literal contractum would have no R assignment. Could later reductions restore one? The step comes from an ordinary instance of the earlier declarations. The original local length bound remains arbitrary. [Lean](formal/FrontierResearch/DomainDescentSplit.lean) · [Review](reviews/domain-descent.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C112](research/claims/C112.md) keeps the selected redex, body, argument and local declarations at both first losses. One ordinary substitution and independent reductions give a failed instance. A finite path on the domain and the actual assignment ends with permanent loss of a specific sort. Can the comparison failure be isolated at a single domain step and made smaller there? [Lean](formal/FrontierResearch/ResidualCallFailure.lean) · [Review](reviews/residual-call.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C111](research/claims/C111.md) locates the first miss of the original sort and the first permanent loss within complete developments of a C100 test. A class of dependent domains preserves the typing through further applications, including when an earlier parameter becomes a product. Can the excluded comparison be queried only at the substitution used at an actual loss? [Lean](formal/FrontierResearch/DependentReadPreserve.lean) · [Review](reviews/dependent-read.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C110](research/claims/C110.md) retains the same normal type on every reduct of a supplied identity expression. Can a single annotation change still destroy all sortings of the result? This and the delayed side alone of a C107 comparison each test EP. A separate head analysis excludes failures with only one exposed use of the actual under a predicate recovery hypothesis. [Lean](formal/FrontierResearch/PredicateHeadTests.lean) · [Review](reviews/predicate-head.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C109](research/claims/C109.md) answers Q035 for systems with the mixed rules. A failing upper pair would need no further arguments, even with a literal return and a domain handling its own sort. The tester moves the lower list into a lambda. Can the original dependent application already fail before that list? [Lean](formal/FrontierResearch/UpperCallFinal.lean) · [Review](reviews/upper-call.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C108](research/claims/C108.md) excludes a normal predicate with at most one use. It also covers repeated uses at stable types without assuming normalization. If Six fails, a normal predicate with exactly two uses suffices. Can the inner call be handled using its actual preceding arguments? [Lean](formal/FrontierResearch/PredicateUseFinal.lean) · [Review](reviews/predicate-use.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C107](research/claims/C107.md) compares one closed predicate on two fixed operators differing by an identity redex. The comparison is equivalent to EP, and its restriction to normal or weakly normalizing predicates is equivalent to Six. Can a failed comparison always be witnessed by a normal predicate? [Lean](formal/FrontierResearch/PredicateBinderFinal.lean) · [Review](reviews/predicate-binder.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C106](research/claims/C106.md) reduces historical EP to changing one fixed declaration J′ to J, with just one contraction in J′. Another equivalent test supplies the fixed identity at J where J → J′ was requested. Even finding any R typing of any reduct suffices. Under Six a failing subject cannot have a normal form. [Lean](formal/FrontierResearch/FixedPredicateTests.lean) · [Review](reviews/fixed-predicate.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C105](research/claims/C105.md) transports substitution and declaration changes at closed polymorphic arrow trees, including ΠX:e.X → X. This excludes the last request at a C104 failure and the second request at a C092 sixth-round miss whenever that request is convertible to a tree. Can the codomain also depend on a term argument of type X? [Lean](formal/FrontierResearch/PolyReturnFinal.lean) · [Review](reviews/poly-return.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C104](research/claims/C104.md) proves the converse of C103. Failure of the sixth-round condition is equivalent to reaching a lost normal form at any prescribed round ≥3 on a seed, or ≥10 after the C100 shift to an eligible Long test. If Six holds, any remaining Long failure needs a specialized local declaration without a normal form. Does a successful shorter product always give a sorted reduct at the last argument? [Lean](formal/FrontierResearch/NormalLossFinal.lean) · [Review](reviews/normal-loss.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C103](research/claims/C103.md) identifies the sixth-round condition in C100 with exact typing of judgments whose context, subject and assignment are all normal. A weakly normalizing C092 test with permanent loss would force a sixth-round loss elsewhere. [Lean](formal/FrontierResearch/PrincipalSupplyFinal.lean) · [Review](reviews/principal-supply.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C102](research/claims/C102.md) covers an arbitrary sequence of literal sort domains, with a result depending on any earlier argument. Can the second domain itself be the first argument, as in ΠX:e.X → X? [Lean](formal/FrontierResearch/SortInputsFinal.lean) · [Review](reviews/sort-inputs.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C101](research/claims/C101.md) extends C087 through a dependent last call even when the result becomes a product. This excludes more normal lambdas in C085 and more inner supplies in C100. Can the result depend on earlier arguments too? [Lean](formal/FrontierResearch/LastCallFinal.lean) · [Review](reviews/last-call.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C100](research/claims/C100.md) restricts the C092 test to two supplied identities. A miss at six on this family is permanent and tests exactly the existence of a sorted reduct in a closed specialization. If EP fails, some inputs keep their sort for arbitrarily many rounds before permanent loss. Would later loss force loss at six on another input? [Lean](formal/FrontierResearch/TwoActualFinal.lean) · [Delay](formal/FrontierResearch/TwoActualIterate.lean) · [Review](reviews/two-actuals.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C099](research/claims/C099.md) proves the applied-argument theorem in Ω⁺ by tracing incompatible assignments to two distinct end sorts of the same domain. What happens when the return itself exposes a dependent product? [Lean](formal/FrontierResearch/FreshAppliedFinal.lean) · [Review](reviews/fresh-applied.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C098](research/claims/C098.md) treats arbitrary expansions of Πz:★ → ★.h (z ★) in ★. The proof replaces a function b by the constant function returning b ★ before marking the surviving argument. Can the comparison also prevent disagreement between old sorts in Ω⁺? [Lean](formal/FrontierResearch/AppliedHoleTest.lean) · [Review](reviews/applied-hole.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C097](research/claims/C097.md) rules out a class of dependent returns. At a failed specialized step some R-typable residual redex would have no typable reduct after contraction. This step precedes the last parameter k. Can we still restore the sort if the result is h (z ★) and there is no visible copy of z as a whole argument? [Lean](formal/FrontierResearch/VisibleArgumentWitness.lean) · [Review](reviews/visible-argument.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C096](research/claims/C096.md) forces loss after actual substitution of a monomorphic identity if EP fails. The requested domain stays sorted throughout a deterministic normalization. One step would destroy every sorting of the larger product. The product and call would each lose all sorts after a single development. The operator's annotation is reducible, so C092 still has its five safe rounds. Can the corresponding specialized contraction on a normal argument lose every sorted reduct? [Lean](formal/FrontierResearch/ActualIdentityFinal.lean) · [Review](reviews/actual-identity.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C095](research/claims/C095.md) isolates one change of a sorted declaration, retaining the seven nodes with an unbounded total binder count. A separate criterion closes the change with the same normal domain on both sides and a normal inhabitant of the new type. Can the permanent loss under the variable survive substituting an actual normal lambda? [Lean](formal/FrontierResearch/SingleChangeFinal.lean) · [Review](reviews/single-change.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C094](research/claims/C094.md) follows every missed sort on C092's test to an infinite sequence in strictly longer contexts. A call leads to permanent loss in the open codomain. A function without any compatible sorted product at the selected call must already be an application. A separate conflict of sorts can intervene outside ★. Can failure be forced at a single change of a sorted declaration? [Lean](formal/FrontierResearch/DependentSpineIdentity.lean) · [Review](reviews/dependent-spines.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C093](research/claims/C093.md) permits convertible replacements inside dependent assignments. A loss at round six of C092's restricted test requires a mismatch at precisely the second supplied argument, with both declarations R-sorted. A dependent result with no independent arrow reduct can still defeat the argument. Can this cause permanent loss? [Lean](formal/FrontierResearch/DependentDomainSix.lean) · [Review](reviews/dependent-domains.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C092](research/claims/C092.md) reduces the question to closed applications of a fixed polymorphic identity. Only the normal body of the left lambda varies. It can encode every local declaration as a product domain around the same seven nodes. In this form every complete development through the fifth keeps the original sort. Can any later one lose it? [Lean](formal/FrontierResearch/ClosedReturnLong.lean) · [Review](reviews/closed-returns.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C091](research/claims/C091.md) carries convertible assignments through any dependent spine. A surrounding abstraction still needs a product formation. In the fixed tests there must be a first specialized declaration without an R-sorted normal representative, and an actual application in that declaration must lose a normal subject or assignment. This excludes C090’s last example. Can a nonnormalizing return block all later sortings? [Lean](formal/FrontierResearch/DependentTransportCriterion.lean) · [Review](reviews/dependent-transport.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C090](research/claims/C090.md) excludes arbitrary finite orders of independent arrows and permits separate repairs of individual lookups. In the smaller equivalent test, the oldest closed parameter is an exactly typed lambda at a product with a genuine dependency. The first lookup escaping both repairs already asks for an R-sorted type after one development. Can the supplied term and subsequent applications be assigned compatible reducts through the dependent codomain? A [positive example](formal/FrontierResearch/SupplyReturnResidual.lean) meets all the remaining conditions on Five. [Lean](formal/FrontierResearch/SupplyReturnSorted.lean) · [Review](reviews/supply-returns.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C089](research/claims/C089.md) gives a substitution test equivalent to universal EP in Ω⁺, and separately to EP in ★. Even λd:e.g e can be kept identical on both sides. Every source declaration is normal. In a failure some later declaration must apply an earlier parameter supplied by a closed lambda. This condition alone can hold on a success. Can a closed normal supply leave every reduct of a normal type's instance without an R sort? [Lean](formal/FrontierResearch/NormalTelescopeSubstitution.lean) · [Review](reviews/normal-specialization.md)

[C088](research/claims/C088.md) [proves in Lean](formal/FrontierResearch/NormalTelescopeCriterion.lean) that one normal application with a normal product suffices for the universal test in Ω⁺, and separately in ★. It does not exclude the other mechanisms in each individual specification. The decisive question is whether the normal return k q (λd:e.m) in Section 1 can ever lack every R sort. [Review](reviews/normal-telescopes.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

[C087](research/claims/C087.md) restricts case 3 in every specification and at every context lower bound. It excludes certain repeated parameters and the identity at any independent arrow chain with normal nonproduct inputs and leaf. [Lean](formal/FrontierResearch/NormalReturnCriterion.lean) · [Review](reviews/normal-returns.md)

[C086](research/claims/C086.md) excludes λz:e.z at any literal sort e from case 3 of [C085](research/claims/C085.md). No normalization is needed for the preservation theorem. The typing of the identity must already use R. A product annotation can expose a further redex and invalidate the lifting proof. This is distinct from [C080](research/claims/C080.md), where a body can first acquire a typing after substitution. [Theorem 16](output/pdf/finite-plans.pdf) · [Review](reviews/literal-identity.md)

[C085](research/claims/C085.md) characterizes failure beyond each given context length. Either all sorts are lost below an inhabited type without a normal form, or an inhabited product without a normal form keeps some sorts but never recovers the requested one, or a normal application to a lambda returns a type with an unsorted normal form. The second case requires different ordinary sorts. [Appendix E](output/pdf/finite-plans.pdf) gives the full premises and proves both directions. It leaves [Q014](research/questions/Q014.md) with cases 1 and 3. [Checks](reviews/lambda-input.md)

[C084](research/claims/C084.md) locates an actual failed return. Along the path in [Appendix D](output/pdf/finite-plans.pdf), a run of external calls is bounded by the covering prefix at its start. Either a persistent failed request has no normal form or the path makes infinitely many further calls outside this test. The prefix can grow at each restart. The open question is whether either kind of path can occur with the required sorting failures. [Checks](reviews/failed-return.md)

[C083](research/claims/C083.md) treats the canonical family with R witnesses. At a minimum covering prefix, no reduct has a certificate as in [Appendix C](output/pdf/finite-plans.pdf). If all binder domains in the reduct are normal, there must be an immediate application body that fails the external-call test. Under reflection this holds without normality. A dependent call can fail that test and still have a certificate. C084 addresses that point with a separate inference proof. [Checks](reviews/local-bodies.md)

[C082](research/claims/C082.md) excludes a family that can keep returning only k (λd:r.x) or k (λd:r.g s) with external variables and literal sorts. Beyond any context length a trap has a member with **no reduct** of either shape. A single failure could still lead elsewhere. The argument follows the youngest declaration used in the requested term. It leaves locally bound heads and retained arguments open. [Appendix B](output/pdf/finite-plans.pdf) · [Review](reviews/request-support.md)

[C081](research/claims/C081.md) characterizes failure separately in each specification. A nonempty family of ordinary sorting requests must meet every finite plan at each member. Each plan makes one request per lambda. Any such family must contain all reducts of certain requests at arbitrarily long contexts. The [looping example](formal/FrontierResearch/FinitePlanControl.lean#L10-L67) can continue indefinitely by choosing plans, starting from an R judgment. Does any family force continuation whatever the plan? [Issue 116](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/116) · [Review](reviews/finite-plans.md)

[C080](research/claims/C080.md) shows that allowing an exact substitution to expose a product already gives the full historical problem. Replacing just F by the identity and testing λd:e.x e suffices. The proof works separately for Ω and ★. [No ordinarily typed earlier body](formal/FrontierResearch/IdentityMapReflect.lean#L103-L136) can specialize to this body up to conversion. The [positive example](formal/FrontierResearch/IdentityMapControl.lean#L13-L55) rules out using that fact alone as a counterexample. [Appendix A](output/pdf/sorted-body.pdf) · [Checks](reviews/identity-map.md)

[C079](research/claims/C079.md) reduces the universal historical question to [the neutral clause alone](formal/FrontierResearch/SortedBodySharp.lean#L21-L35). The one-sort equivalence is separate. For a domain with no product reduct, a [single typing](formal/FrontierResearch/SortedBodyProbe.lean#L12-L102) detects substitution for all bodies under exact maps preserving this restriction. A failing sorted body needs at least five nodes. In this class every reduct of the argument needs at least three. The [matching conditional witnesses](formal/FrontierResearch/SortedBodySharp.lean#L64-L83) use one root contraction. What remains is a typed reduct of J in the [restricted test](formal/FrontierResearch/SortedBodyTest.lean#L15-L25).

[C078](research/claims/C078.md) characterizes the arguments a:e for which the tracked application rule works uniformly, assuming R typing, e:e and (e,e,e). A path W₀ to a term with no distinct reduct is necessary and sufficient. Testing one fresh q suffices even for finite sequences of changes. The application q a has an R type in both outcomes. [Appendix C](output/pdf/tracked-applications.pdf) · [Lean](formal/FrontierResearch/ArgumentCriterionSort.lean#L78-L104) · [Review](reviews/argument-criterion.md)

[C077](research/claims/C077.md) extends the local application theorem to every argument with no distinct reduct and no outer lambda. The [first two appendices](output/pdf/tracked-applications.pdf) cover a literal sort and the closed normal lambda example. Neither hypothesis can be removed from the general rule. A [closed normal lambda](formal/FrontierResearch/StationaryArgumentTyping.lean#L53-L70) can defeat every tracked result type. The application still has an R type. [Lean](formal/FrontierResearch/StationaryArgumentApply.lean#L22-L63) · [Review](reviews/stationary-arguments.md)

[C076](research/claims/C076.md) checks the changed function in λd:e.x d when the argument stays a variable. It gives a further sufficient test for both direct calls and the five-node problem. A closed, sorted argument can defeat the stronger conclusion even though the application has a type. [Lean](formal/FrontierResearch/VariableArgumentReplay.lean#L47-L111) · [Limit](formal/FrontierResearch/VariableArgumentBoundary.lean#L32-L46) · [Checks](reviews/variable-arguments.md)

[C075](research/claims/C075.md) permits open domains when earlier variables stay variables. To recover a direct call, one may first reduce its argument and check the type there. [That reduction can be essential](formal/FrontierResearch/PrefixControl.lean#L95-L124). This further restricts both five-node tests. All three exclusions can hold on a success, even when the written domain has a normal form. [Proof](formal/FrontierResearch/PrefixMatch.lean#L9-L44) · [Review](reviews/prefix-calls.md)

[C074](research/claims/C074.md) permits skipping a parameter with a proof about its uses, or retaining it when its domain transforms to a closed normal term. Both rules preserve exact R sorts. They handle two expansions ending in h (z ★). A potential failure of [C068](research/claims/C068.md) must lack both a permitted route from W to a product and a permitted route from I to a reduct of J. [Both restrictions can hold on a success](formal/FrontierResearch/DelayedTreeControl.lean#L146-L223). [Review and replay](reviews/delayed-trees.md)

[C073](research/claims/C073.md) proves both substitution and declaration change when A reduces to Πz:C.h z under the stated domain conditions. It includes [Q041](research/questions/Q041.md)'s expanded example with C = ★ → ★. One can track the surviving occurrence through arbitrary reductions even if a substituted lambda forms a redex. The full question over arbitrary expansions with z used as a function remains open. [Review](reviews/marked-stop.md) · [Lean](formal/FrontierResearch/MarkedStopSubst.lean#L104-L126)

[C069](research/claims/C069.md) defers the sort test until a real product premise. [C070](research/claims/C070.md) reduces historical EP to one contraction in Ω. [C071](research/claims/C071.md) makes k (λd:e.g e) the unique type of f g even for a literal product and a one-step join. The minimum size seven for a failing assignment is conditional and specific to ★. [C072](research/claims/C072.md) shows why testing all ordinary arguments costs full EP even in a bare example of [Q041](research/questions/Q041.md). Its actual substitution works. [Checks](reviews/seven-checks.md) · [Ownership](reviews/parallel-integration.md#14-december-follow-up)

[C068](research/claims/C068.md) verifies the five-node proposal in [issue 74](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/74) and establishes a separate Ω criterion. The positive product test allows different product reducts for the call and the sorting. The exact final rule holds for functional or product-total systems if no lambda has an application as its immediate body anywhere in the declarations, subject or assigned type. The remaining test has a single literal sort as argument. [Lean](formal/FrontierResearch/SortArgumentFixed.lean) · [Scope and review](reviews/sort-argument.md)

[C067](research/claims/C067.md) moves the two steps to separate components of a dependent product. The chosen arguments are bound variables with exact domains. A typed common reduct forces the original fourth product to have sort e, even with just the two side typings. Existence still requires a typed reduct of h a b[a/x] when a may have only a reduct of A as its type. [Lean](formal/FrontierResearch/DisjointProductSides.lean#L49-L63) · [Review](reviews/disjoint-products.md)

[C066](research/claims/C066.md) asks for a common R-typable reduct of two one-step reducts of a single closed term. All three inputs have the very same sort e in Ω. One may restrict to incomparable sides with a fourth corner that reduces to every common reduct. Does any reduct of the fourth corner have an R typing? [Lean](formal/FrontierResearch/TypedDiamondTest.lean#L85-L108) · [Review](reviews/typed-diamond.md)

[C065](research/claims/C065.md) settles the two comparable directions in the closed product test in Q. In that system, a term with any R type and ordinary sort b must have R sort b **on the same subject**. It remains to find a common R-typable reduct for incomparable pairs. Raw paths and an arbitrary endpoint type suffice. [Proof](formal/FrontierResearch/SameSubjectPairs.lean#L44-L75) · [Review](reviews/same-subject.md)

[C064](research/claims/C064.md) reduces historical EP to the closed call **(λg:(X → Y). λx:X. λd:b. g x) (λy:X.y)** in a system adding one rule to P. If the call is R-typed then Y has a b-sorted reduct. Some reduct of the first contractum is R-typable exactly when X has one too. Does this always hold? [Lean](formal/FrontierResearch/ClosedIdentityTest.lean#L62-L69) · [Review](reviews/closed-identity.md)

[C063](research/claims/C063.md) gives three cases for the two closed products. In the e against q case, any failure requires a used argument which cannot receive the original annotation on any reduct. [A checked example](formal/FrontierResearch/OuterRulesControl.lean#L54-L77) meets both conditions and still succeeds. [Verification](reviews/outer-rules.md)

[C062](research/claims/C062.md) reduces the historical question to one declaration in an extension of Θ by two sorts. Equivalently, two closed products of sorts a and b can have the same domain and reach the same term by contracting once in each body. Must some reduct of the first product have R sort b? [Proof and controls](reviews/singleton.md) · [Issue 87](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/87)

[C054](research/claims/C054.md) reduces the universal question to one three-node subject in Θ. [C060](research/claims/C060.md) isolates one seven-node normal product over a prefix that already passes the external test. The inner sort must be distinguished from the external r. It remains to prove or refute the finite-table implication [Need](formal/FrontierResearch/ExtraArgument/Fixed/Sharp.lean#L10-L17). This includes the dependencies in the given context. [Issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83)

[C055](research/claims/C055.md) and [C056](research/claims/C056.md) keep the original declaration and recover an unchanged body conditionally. [C058](research/claims/C058.md) removes two declarations at matching nested abstractions. [C057](research/claims/C057.md) and [C059](research/claims/C059.md) prove the pointwise fork equivalence even with missing rules for inert inputs. See the [release inventory and verification](reviews/parallel-integration.md). The [proposals](notes/parallel-readings.md) on the diagonal and terminal cases remain separate.

[C048](research/claims/C048.md) resolves [Q043](research/questions/Q043.md). Every finite table supporting a failure needs an odd return reaching an active product result. [C045](research/claims/C045.md) needed only activity for its obstruction. The [five-sort example](formal/FrontierResearch/InertModel/LeafTest.lean) separates the two hypotheses. The diagonal case remains outside both.

[C051](research/claims/C051.md) gives a weaker condition for the two-variable equivalence. A column at non-inert sorts makes product exposure and direct calls equivalent to EP in that same specification. The C047 extension satisfies this condition. [Checks and limits](reviews/normal-domain.md)

[C049](research/claims/C049.md) distinguishes missing an exact sort from missing that sort on every reduct. [C050](research/claims/C050.md) weakens the rule test for the pointwise two-variable equivalence. [Seven sorts](formal/FrontierResearch/PairedFit.lean#L34-L100) separate the conditions. Neither result proves the two-variable test.

[One unused binder](output/pdf/one-unused-binder.pdf) proves the reduction to [Q023](research/questions/Q023.md). Does the first argument of a constant function preserve R typing at some reduct of the original type? One fixed specification suffices.

[One application of two variables](output/pdf/two-variables.pdf) proves [C019](research/claims/C019.md), which reduces the universal historical problem to [Q017](research/questions/Q017.md). The open condition asks whether any typable call f x with independent declarations has some type whose sorting also uses only reductions. The equivalence uses one extra sort to handle multiple possible sorts.

[C015](research/claims/C015.md) reduces the functional case and, separately, the case with products for every pair to a single system. [Q014](research/questions/Q014.md) asks about ★:★ with rule (★,★,★).

[C016](research/claims/C016.md) shows that some erased types cannot be restored exactly, even when EP holds. This limits the transfer method.

[C014](research/claims/C014.md) proves EP when every rule (s,t,u) has rank(s) &lt; rank(u) and rank(t) ≤ rank(u). The two inequalities control every later argument even if one type has several sorts.

[C013](research/claims/C013.md) proves it for every specification where the result sorts and domain sorts of product rules are disjoint. The general test now needs only an exact substitution of a lambda. The remaining issue is how to follow contractions after that substitution.

[One open call tests cofinality](output/pdf/one-open-call.pdf) shows why the choice of paths alone does not settle it. We must still show that the selected changes to the codomain of a sorted product preserve its formation without expansion.

The [second four-page note](output/pdf/parallel-development.pdf) proves the lambda test and the sharp delay bound. The [first note](output/pdf/one-codomain.pdf) treats a single codomain. A [second equivalence](research/claims/C004.md) isolates applications.

The [parallel proof](research/claims/C006.md) reduces the question to a single development of an introduced lambda. Allow a reduction of the context as in C004. Can the developed annotation and body be reduced further so that the lambda has a reduction-only typing below the original product? This is [Q005](research/questions/Q005.md).

The [direct-call equivalence](research/claims/C005.md) leaves [Q004](research/questions/Q004.md) in a fixed context. The open step is to handle later reductions after substitution, even when the argument was given only a reduct of the declared domain.

An equivalent gap is [Q003](research/questions/Q003.md). Take an R-typed application at a sort. Reduce a suffix of its context with R-sorted declarations. Reduce the application arbitrarily. Can some further reduct be typed in R at the same sort? To refute EP, exhibit a case where no such reduct exists.

[C007](research/claims/C007.md) proves simultaneous development for aligned calls. A separate family needs exactly n rounds on the assigned product for each n. [Q006](research/questions/Q006.md) asks for a finite delay for each input.

[C008](research/claims/C008.md) gives an exact type at which to test the developed term. The sole use of EP on the forward route is [Q007](research/questions/Q007.md), advancing a product codomain once under substitution.

[C009](research/claims/C009.md) rules out induction on the grade alone. An input of grade zero can require any minimum grade after one development. [Q008](research/questions/Q008.md) asks whether the original product proof can still be used after substitution.

[C010](research/claims/C010.md) proves preservation for selected calls with arbitrary input proofs. The final matching assumption forces every annotation in one example. [Q009](research/questions/Q009.md) asks whether using the whole redex avoids this limit.

[C011](research/claims/C011.md) shows one identity call forces cofinality of raw paths under precise closure laws. The new test still needs product formation. [Q010](research/questions/Q010.md) asks about restricting substitutions.

[Further source checks](sources/README.md) cover earlier criteria, Siles’s delayed premise and the jiamo level theorem. They also record an objection to the induction in Poll’s Lemma 10. No repository proof uses it.

[Two independent readings](reviews/probe-paper.md) checked the one-call argument and the distinction between the printed and historical rules.

[C012](research/claims/C012.md) forces cofinality on ordinary typed terms via a fresh erased argument. A variable-headed test works with an additional product rule. [Q011](research/questions/Q011.md) is resolved by C013. Any failure admits a witness with a lambda argument.

[Q012](research/questions/Q012.md) asks how far the result for disjoint sorts can extend when a product may itself be a domain.

[Passing one lambda to another](output/pdf/passing-a-lambda.pdf) proves C013 and the printed counterexample in four sections with four proof appendices.

Exact assigned images in [Q013](research/questions/Q013.md) can be restored whenever a compatible ordinary body type can replace the codomain in an ordinary product. This suffices for the transfer to [Q014](research/questions/Q014.md).

[When one sort suffices](output/pdf/one-sort.pdf) gives the class equivalences and the obstruction to exact lifting in five pages.

[C017](research/claims/C017.md) gives historical EP from normalization of binary marks. The system-wide weak normalization corollary uses a separate external theorem. [Q015](research/questions/Q015.md) tests descent only where needed in a stored codomain.

[Keeping the codomain under the binder](output/pdf/stored-codomain.pdf) gives the proof of C017. The review distinguishes the raw terms in the induction from the decorated endpoints.

[C018](research/claims/C018.md) refutes the selective descent hypothesis of [Q015](research/questions/Q015.md). Every decoration of one closed identity permits infinite descent. The identity itself has an R proof. [Q016](research/questions/Q016.md) asks what result type the body actually needs.

[C020](research/claims/C020.md) attains arbitrarily large finite costs in the two-variable test. The depth counts moves into a lambda result type along a specified branch. [Q018](research/questions/Q018.md) asks for a single input forcing all depths. No such input is established.

[C021](research/claims/C021.md) excludes direct forwarding through variables for normalizable declarations. [Q019](research/questions/Q019.md) tests a function argument when the same slot accepts a concrete identity.

[C022](research/claims/C022.md) answers Q019. The identity and the full open call require unbounded paths through products. [Q020](research/questions/Q020.md) separates existence of such types from forcing a sorting obligation.

[C023](research/claims/C023.md) characterizes a proposed recursive type by typing a single cycle. That cycle at ★ cannot be a first failure of EP. [Q021](research/questions/Q021.md) asks about one fixed erasing test for all specifications.

[C024](research/claims/C024.md) answers Q021. A single contraction inside a discarded argument in one fixed specification tests historical EP across every specification. [Q022](research/questions/Q022.md) asks whether this preserves typing.

[C025](research/claims/C025.md) narrows C024 to one fixed contraction. Equivalently one can ask if Final survives an unused binder. [Q023](research/questions/Q023.md) isolates the strict mismatch.

[C026](research/claims/C026.md) gives a rule test extending both C015 and the pointwise result of C019. [Q024](research/questions/Q024.md) asks whether allowing a reduct at the application removes the remaining obstruction.

[C027](research/claims/C027.md) proves two exact pointwise criteria. The two-variable test moves an R-sorted codomain to a convertible domain if a reduct at some sort is allowed. [Q025](research/questions/Q025.md) asks whether one sorted product suffices.

[C028](research/claims/C028.md) proves that an R typing of one reachable product body suffices, even when tested just in Ω. [Q026](research/questions/Q026.md) asks whether such a body always exists.

[C029](research/claims/C029.md) reduces the universal problem to one substitution in Ω. Any typing of any reduct suffices. [Q027](research/questions/Q027.md) asks whether this is always possible.

[C030](research/claims/C030.md) proves immediate substitution when parts of a declaration reduce to products of sorts. [Q028](research/questions/Q028.md) asks about arbitrary reductions to a declaration with a sort.

[C031](research/claims/C031.md) proves context change at a convertible sorted declaration without product reducts. [Q029](research/questions/Q029.md) proposes to test a single contraction inside a product declaration.

[C032](research/claims/C032.md) reduces the universal problem to one contraction inside a sorted declaration. The old type may be impossible by reductions alone. Existence of any typing for any reduct remains open. [Q030](research/questions/Q030.md) proposes alternating tests for arguments.

[C033](research/claims/C033.md) proves EP for some cyclic rules and gives an exact odd-walk obstruction on argument tests. The walks ignore direction and the arrows require unbounded evidence. [Q031](research/questions/Q031.md) asks about unrestricted axioms.

[C034](research/claims/C034.md) proves EP with arbitrary axioms if each product has the colour of its codomain and the opposite colour to its domain. The two argument tests agree on product trees in every system. [Q032](research/questions/Q032.md) proposes combining colours and ranks.

[Alternating product rules](output/pdf/alternating-products.pdf) gives a direct proof of C034 from the two argument classes of C033. [The paper review](reviews/alternating-paper.md) covers both appendices. Historical EP for the diagonal rule and the general problem remain open.

[C035](research/claims/C035.md) strengthens the odd-walk criterion. Each failure gives nonempty even and odd walks to the same next triple, repeated indefinitely and following arrows forward. [Q033](research/questions/Q033.md) asks whether every intermediate triple can have a lambda subject with a reduction-only proof.

[C036](research/claims/C036.md) answers [Q032](research/questions/Q032.md). Historical EP holds if every closed walk from product results to inputs has an even number of domain steps. For one judgment a single supporting finite table with this property suffices. The [examples](formal/FrontierResearch/SignedTest.lean) prove the converse false. [Q034](research/questions/Q034.md) tests allowing some odd walks. The unrestricted [one-contraction test](research/claims/C032.md) remains open.

[Closed walks in the product rules](output/pdf/signed-rules.pdf) proves [C036](research/claims/C036.md) in four sections with three appendices. The [paper review](reviews/signed-paper.md) records the reconstruction. This leaves [C032](research/claims/C032.md) open for arbitrary specifications.

[C037](research/claims/C037.md) resolves [Q033](research/questions/Q033.md) and also locates two upper lambdas in one context with matching R typings. The immediate substitution works. A failure occurs on some later reduction after a possibly empty list of lower arguments. [Q035](research/questions/Q035.md) asks whether this list can always be empty.

[C038](research/claims/C038.md) excludes an identity argument in a looping family. It does not exclude all the proposals in [Q020](research/questions/Q020.md). [Q036](research/questions/Q036.md) moves the change of type to the head of a proposed forced application.

[C039](research/claims/C039.md) rules out one open head computation in [Q036](research/questions/Q036.md). Closed families remain possible candidates. [C040](research/claims/C040.md) answers [Q037](research/questions/Q037.md). Direct calls cannot force an infinite sequence. [Q038](research/questions/Q038.md) allows an identity around a bound variable.

[C041](research/claims/C041.md) forces an odd return through an active sort or through a sort allowing a type argument in the same component. The latter was the difficult case of [Q034](research/questions/Q034.md). [C042](research/claims/C042.md) answers [Q039](research/questions/Q039.md) at ΠX:t.X. More arguments are possible even in passing instances. [Q040](research/questions/Q040.md) allows a functional domain.

[C043](research/claims/C043.md) gives exact substitution and change of a sorted declaration when every resulting type reduces to a lambda-free term, including the inert region of [Q034](research/questions/Q034.md). It leaves arbitrary further reductions open. [Q041](research/questions/Q041.md) asks about terminal applications.

[C044](research/claims/C044.md) answers [Q040](research/questions/Q040.md) for A → A at a free variable A. For general T, [Q042](research/questions/Q042.md) tests just λY:o.λf:T.h Y (f a₁ … aₖ) after adding two sorts. This test is equivalent to [Q034](research/questions/Q034.md). Both are now proved by C045.

[C046](research/claims/C046.md) forces repeated supplies on an infinite path. [C052](research/claims/C052.md) and [C061](research/claims/C061.md) reduce the existence problem to testing a fixed contraction in a closed product. [Q044](research/questions/Q044.md) and the actual selections in [Q038](research/questions/Q038.md) remain open. [C047](research/claims/C047.md) gives a conditional minimal assignment with five syntax nodes. [C053](research/claims/C053.md) answers [Q045](research/questions/Q045.md) positively. One preceding argument permits infinite visits, even with literal r. The resulting stream already supplies earlier sorted answers by C054. [E001](experiments/records/E001.md) is inconclusive.

The [first-round integration](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/05d4eb44784d489268a6fe305734ee756eb157eb) includes #61 and #62, C044 and C045. [Research checks](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/actions/runs/49147646574) and [Lean checks](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/actions/runs/49147646611) passed at that revision. [Issue 73](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/73) records the [proof of Q043](reviews/leaf.md).

[A055](research/approaches/A055.md) covers the first [ten working papers](README.md#working-papers). Future updates must publish the LaTeX and matching PDF together. See [the standing requirement](research/PLAN.md#paper-publication).

| Work | Session | Evidence |
|---|---|---|
| A001 | TLCA-23 sources | Source review e5a8e43 |
| A002, C001 | TLCA-23 literal | Printed rule only, integrated 6a5c406 |
| A003, A004 | TLCA-23 beta and regular | Confluence acbbfde, type correctness df8455f |
| A005, C002 | TLCA-23 repair | Abstraction criterion be88607 |
| A006 | TLCA-23 paper | Four pages b8d9fc0, reviews 2d09155 |
| A007, C003 | TLCA-23 application | Sufficiency 42ccab8 |
| A008, C004 | TLCA-23 subject | Necessity 0e6933d |
| A009, C005 | TLCA-23 redex | Direct calls f9701a2 |
| A010, C006 | TLCA-23 parallel | Parallel projection and lambda criterion aec581f |
| A011, C007 | TLCA-23 lockstep | Development and delay family 9f664df |
| A012 | TLCA-23 parallel-note | Paper on the lambda test and delay family 170a6a6 |
| A013, C008 | TLCA-23 budget | Exact graded test 167bff4 |
| A014, C009 | TLCA-23 growth | Grade growth 32e9967 |
| A015, C010 | TLCA-23 layers | Restricted preservation and its limit acabdf1 |
| A016, C011 | TLCA-23 probe | A single open call a4c2a57 |
| A017 | TLCA-23 bibliography | Source comparison and four additional digests |
| A018 | TLCA-23 probe-note | Reviewed paper 867d6b0 |
| A019, C012 | TLCA-23 erasure | Typed paths and fresh argument 6312dcc |
| A020, C013 | TLCA-23 functions | Exact substitution and disjoint rules ce97d0f |
| A021 | TLCA-23 functions-note | Paper and proof appendices 7e23cd7 |
| A022, C014 | TLCA-23 ranks | Argument lists and product ranks 73198f0 |
| A023, C015 | TLCA-23 reflection | Sort erasure and restoration 14b773b |
| A024, C016 | TLCA-23 multivalued | Exact restoration fails 3fbba95 |
| A025 | TLCA-23 sorts-note | Paper on sort restoration 58074d0 |
| A026, C017 | TLCA-23 marks | Intrinsic marked induction f7f6de3 |
| A027 | TLCA-23 marks-note | Paper on the normalizing case 1397800 |
| A028, C018 | TLCA-23 loop | Typed obstruction to selective descent 078c3b7 |
| A029, C019 | TLCA-23 pair | Two-variable criterion af1236f |
| A030 | TLCA-23 pair-note | Paper and appendices 8fed647 |
| A031, C020 | TLCA-23 descent | Sharp finite depths 1206f9c |
| A032, C021 | TLCA-23 spine-loop | Paths through products f60e8c0 |
| A033, C022 | TLCA-23 disjoint | Two readings 5a6325e |
| A034, C023 | TLCA-23 type-equation | Cycle and fixed point 12d4163 |
| A035, C024 | TLCA-23 universal-table | Fixed system, finite tables and one contraction 16351a0 |
| A036, C025 | TLCA-23 constant-call | Root test and unused binder d305cef |
| A037 | TLCA-23 constant-note | One unused binder b7e57ea |
| A038, C026 | TLCA-23 sort-paths | Changing a sort eac2af7 |
| A039, C027 | TLCA-23 sort-repair | Pointwise equivalences 8269456 |
| A040, C028 | TLCA-23 product-head | Product exposure c267c8b |
| A041, C029 | TLCA-23 head-call | Weak-head projection and substitution 39c6888 |
| A042, C030 | TLCA-23 binder-change | Changed declarations and substitution baf7ca9 |
| A043, C031 | TLCA-23 neutral-type | Context change and substitution 63aaa39 |
| A044, C032 | TLCA-23 context-step | One contraction in a declaration f6bf67a |
| A045, C033 | TLCA-23 alternating | Pivotal arguments and two colours e6bca40 |
| A046, C034 | TLCA-23 tree-colour | Arbitrary axioms under alternating product rules 45a9809 |
| A047 | TLCA-23 colour-paper | Alternating product rules 2cbd194 |
| A048, C035 | TLCA-23 directed | Repeated forward walks of opposite parity 27c96f5 |
| A049, C036 | TLCA-23 signed-rules | Even domain parity on closed rule walks 56491e1 |
| A050 | TLCA-23 signed-paper | Closed walks and EP 224c6c0 |
| A051, C037 | TLCA-23 lambda-gap | Two upper lambdas and walks through introductions 903a4eb |
| A052, C038 | TLCA-23 twin-stream | Descent in a finite common reduct 66c5b93 |
| A053, C039 | TLCA-23 cast-head | Open head computation and controls 4f98dcc |
| A054, C040 | TLCA-23 direct-demand | Finite descent through direct calls 36e06eb |
| A055 | TLCA-23 latex | [Ten editable papers and matching PDFs](reviews/latex.md#public-verification) verified on public main at 0816011. |
| A056 | TLCA-23 publication | [Merged work and public paper checks](reviews/publication.md) on 9b9839a. |
| A057, C041 | TLCA-23 active-walk | Odd returns through a specified sort fe440a7 |
| A058 | TLCA-23 component-paper | [Refinement](output/pdf/component.pdf) of the parity test, with [checks](reviews/component-paper.md). |
| A059, C042 | TLCA-23 fresh-spine | [Domain before substitution](reviews/fresh-spine.md) at 8710415. |
| A060, C043 | TLCA-23 result-family | [Substitution at a family of result types](reviews/result-family.md) at b6ec501. |
| A061 | TLCA-23 family-paper | [Substitution at a reduced type](output/pdf/result-family.pdf) with [build and readings](reviews/result-family-paper.md). |
| A062, C044 | TLCA-23 wrap-gap | [One function argument](reviews/wrap-gap.md) at 83bd34a. |
| A063, C045 | TLCA-23 inert-model | [Two-context proof and controls](reviews/inert-model.md) at 3734892. |
| A064, C046 | TLCA-23 wrapped-calls | [First round](reviews/wrapped-calls.md) at 7d52530. |
| A065, C047, E001 | TLCA-23 pair-witness | [First round](reviews/pair-witness.md) at 685fb36. |
| A066 | TLCA-23 replay-once | [Coverage and clean check](reviews/replay-once.md) at 8cf6319. |
| A067 | TLCA-23 odd-paper | [New paper and two readings](reviews/odd-walk-paper.md) on C045. |
| A068 | TLCA-23 editions | [Twelve standalone articles](reviews/editions.md) at ad9a6a8. |
| A069, C048 | TLCA-23 leaf | [Reduction of representatives](reviews/leaf.md) at 725799a. |
| A070 | TLCA-23 leaf-paper | [Four-page article and review](reviews/active-results.md) on C048. |
| A071, C049 | TLCA-23 finite-obstruction and paired-sort | [Paired comparison and controls](reviews/paired-sort.md). |
| A072, C050 | TLCA-23 paired-fit | [Combination and strictness](reviews/paired-fit.md). |
| A073, C051 | TLCA-23 normal-domain, with the proposal from finite-obstruction | [Normal domain, column and strictness](reviews/normal-domain.md). |
| A074 | TLCA-23 domain-paper | [Four tests in a fixed specification](reviews/normal-domains-paper.md). |
| A075, C052–C056, C058, C060–C061 | TLCA-23 lead and [individual investigators](reviews/parallel-integration.md) | [Six handoffs and later refinements](notes/parallel-readings.md). |
| A076, C057 | TLCA-23 local-fork | [The full extension](formal/FrontierResearch/LocalFork.lean) including new sorts. |
| A077, C059 | TLCA-23 inert-input | [The fork under a partial column](formal/FrontierResearch/InertInput.lean). |

[Plan](research/PLAN.md) · [Index](research/INDEX.md) · [Formal checks](formal/README.md)
