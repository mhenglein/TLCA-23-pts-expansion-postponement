# Proof route

13 December 2026 · Codex TLCA-23 · base 92f83a9 · exploratory

1. [A001](approaches/A001.md) separates the displays. For the literal rule test a variable whose only starting type is a sort. Exhibit a sorted redex reducing to that sort. Check both derivability and impossibility by inversion.
2. For [historical EP](problem.md), induct on ordinary typing to infer a reduct of the requested type. At variables and weakening, the declaration premise ends in an irreducible sort. Formation has two such premises. At conversion, join the inferred type and the new type by confluence. At application, invert reduction of the product, join both domain reducts, reduce the function type and argument type to match, then substitute the unchanged argument in the reduced codomain.
3. At abstraction the body has some B′ with B →* B′. The other premise gives exactly Πx:A.B at a sort. It remains to type Πx:A.B′ at a sort using reduction alone. [Q001](questions/Q001.md) would suffice. A common reduct alone supplies no derivation of this new subject. Test transport under changes to the binder and substitution across a contracted head redex. Avoid assuming normalization or unique sorts.
4. Recover the final sorted premise as in the problem statement. Review the ordinary proof and definitions independently. Replay audited Lean declarations from a clean checkout. Until step 3 is settled the general conclusion stays open.

## Paper publication

[Issues 70](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/70) and [71](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/71) set the layout for this release and future updates. Use self-contained editable LaTeX on A4 with 11pt Latin Modern, 3 cm margins, numbered mathematical statements and proofs, conventional displays, references and a separate Lean verification section. Preserve all previous claims, qualifications, credits, link targets and PDF URLs. Check the comparison, clean builds, renders and public copies. Keep the scorecard link to [two variables](../output/pdf/two-variables.pdf).

[Issue 55](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/55) applies now and to **every subsequent paper update**. Maintain editable, compilable LaTeX and all local dependencies. Build each matching PDF from clean source, inspect the pages, preserve accurate attribution and label open problems. Link every source and PDF directly from the root README. Publish together on public main. Check the public bytes, links, commit and workflow results before recording completion. Follow the [paper guide](../paper/README.md) and [verification record](../reviews/latex.md). The proof goal stays open.

## 13 December 2026

[A003](approaches/A003.md) and [A004](approaches/A004.md) discharge confluence, weakening and ordinary type correctness. [A005](approaches/A005.md) weakens step 3. A common codomain at any sort suffices. [C002](claims/C002.md) proves this is exact. Next attack [Q002](questions/Q002.md) by following a proposed reduction of the codomain past head contractions. Check the contracted argument at a reduct of the declared domain. Ordinary substitution requires equality there.

[A007](approaches/A007.md) reduces the positive test to applications under a possibly reduced context. [A008](approaches/A008.md) proves necessity. For [Q003](questions/Q003.md) split paths according to whether the outer application is ever contracted. For a contraction, test if the application can first be retyped with a common argument type and binder annotation. The context and resulting body must still support the requested sort after later substitutions. Do not treat an untyped join as a typing proof.

[A009](approaches/A009.md) splits paths at the first outer contraction and uses a separate domain and codomain invariant under variable renamings. [C005](claims/C005.md) removes changes of context from the remaining test at the cost of considering arbitrary result types. [Q004](questions/Q004.md) asks about direct calls and their residual paths.

[A010](approaches/A010.md) counts parallel steps. The projection lemma retains the number of remaining rounds across arbitrary repair paths. [C006](claims/C006.md) restricts the test to one complete development of an introduced lambda under context reduction. [Q005](questions/Q005.md) asks for compatible derivations of the developed body and a suitable codomain.

[A011](approaches/A011.md) tests developing the context, term and assigned type together. [C007](claims/C007.md) proves a fragment and rules out every constant bound on the type delay. For [Q006](questions/Q006.md), test whether each derivation has a finite delay based on the domain changes it uses.

[A012](approaches/A012.md) gives a direct four-page argument for the lambda test and the exact delay family. It shortens the route from arbitrary requests to EP by requesting the codomain in its original context.

[A013](approaches/A013.md) turns the existential bound into [one prescribed typing](claims/C008.md). The number counts mismatches at exposed calls. [Q007](questions/Q007.md) asks whether an additional development of the product codomain is always possible under substitution. Test whether grading the developed terms gives a decreasing measure.

[A014](approaches/A014.md) rules out any bound on the grade after one round in terms of the previous grade alone. [Q008](questions/Q008.md) asks what can be retained of a product proof when a later substitution exposes new calls.

[A015](approaches/A015.md) reuses the product induction after a selected round. [C010](claims/C010.md) proves the extension and a limit imposed by variable domains. [Q009](questions/Q009.md) tests permission based on the whole redex.

[A016](approaches/A016.md) proves a single test for cofinality even with permissions on whole redexes. [C011](claims/C011.md) uses arbitrary raw substitutions. [Q010](questions/Q010.md) separates the case of typed substitutions.

[A017](approaches/A017.md) records additional prior criteria, the delayed lambda rule, a qualification to Poll’s substitution argument and a non-normalizing example covered by existing work. Keep restrictions on the specification distinct from restrictions on the reduction paths.

[A018](approaches/A018.md) gives the four-page argument for [C011](claims/C011.md). Distinguish closure under arbitrary substitution on raw terms from the typed test that forces cofinality. The next question concerns the use of the two distinct annotations under a typing constraint.

[A019](approaches/A019.md) uses a fresh last argument to force cofinality with ordinary typed substitutions. [C012](claims/C012.md) gives a test for every specification and a variable-headed version under an extra rule condition. [Q011](questions/Q011.md) asks if a possible failure of EP must involve passing a lambda as an argument.

[A020](approaches/A020.md) reduces historical EP to [passing a lambda at the exact binder type](claims/C013.md). This proves EP when no rule result sort is a domain sort. [Q012](questions/Q012.md) tests whether well-founded increases from domain sort to result sort could suffice.

[A021](approaches/A021.md) explains [C013](claims/C013.md) in four pages with the typing rules, a worked separation, the proof of the exact test and a class satisfying it. Four appendices give the reduction and typing arguments. The proof makes no claim that all systems satisfy that test.

[A022](approaches/A022.md) gives [a criterion for finite sequences of arguments and a theorem for ranked systems](claims/C014.md). The weak inequality on the codomain is needed by the proof. Q012 stays open with only the domain comparison. [Q013](questions/Q013.md) asks how much the one-sort system controls other systems with cycles.

[A023](approaches/A023.md) proves [exact restoration of assigned types](claims/C015.md) for two classes of systems. [Q014](questions/Q014.md) asks whether expansion postponement holds in their common one-sort test case. This is distinct from the test of the multivalued boundary in Q013.

[A024](approaches/A024.md) resolves [Q013](questions/Q013.md) negatively in general. [The counterexample](claims/C016.md) still admits postponement. It leaves open weakening the exact image equality to reduction.

[A025](approaches/A025.md) presents the two class equivalences and their limit in [When one sort suffices](../output/pdf/one-sort.pdf). It clarifies the prefix argument after independent review.

[A026](approaches/A026.md) proves [the implication from binary marked normalization](claims/C017.md). This yields a proof for system-wide weak normalization using Villatoro's Theorem 5.3. [Q015](questions/Q015.md) asks whether a more selective descent can work without that assumption.

[A027](approaches/A027.md) presents the marked proof and its external hypothesis in [Keeping the codomain under the binder](../output/pdf/stored-codomain.pdf). Only the recursive call on the codomain needs to follow a reduction before using induction.

[A028](approaches/A028.md) refutes the premise of [Q015](questions/Q015.md) in the one-sort system by [a typed looping family](claims/C018.md). The identity has a direct proof despite the infinite possible descent. [Q016](questions/Q016.md) asks which result type the body actually needs.

[A029](approaches/A029.md) proves [a uniform equivalence for two variables](claims/C019.md). The test asks for any sorted assignment to f x after two independent declarations. It needs no prescribed reduction strategy. [Q017](questions/Q017.md) asks whether one can always supply it.

[A030](approaches/A030.md) explains the two-variable equivalence in [four pages and two proof appendices](../output/pdf/two-variables.pdf). The proof uses the test on extensions to recover a particular sort. The selective descent refuted by C018 is unnecessary for the equivalence.

[A031](approaches/A031.md) forces [arbitrarily many nested visits to introduction products](claims/C020.md) even for the subject f x. [Q018](questions/Q018.md) asks for one fixed input that forces every finite lower bound. The current examples each have a sorted result.

[A032](approaches/A032.md) tests a longer call. [C021](claims/C021.md) gives the short version a sorted result. In the longer version it forces a repeated path through products or a specific bound variable. [Q019](questions/Q019.md) asks whether the open call and the concrete identity can use the same parameter type.

[A033](approaches/A033.md) resolves [Q019](questions/Q019.md). Using both calls forces [the full repeated path](claims/C022.md) even when functions and products are passed. [Q020](questions/Q020.md) asks whether nonnormalizing types can satisfy both simultaneous requirements and force the needed visit.

[A034](approaches/A034.md) shows that [typing one explicit cycle](claims/C023.md) would give a fixed point operator. Postponement at the cycle at ★ reduces to its two inputs. The equation is open. [Q021](questions/Q021.md) tries a different route by restricting every specification to one test of a closed erasing application.

[A035](approaches/A035.md) answers [Q021](questions/Q021.md). [One contraction inside a discarded argument](claims/C024.md) in a fixed countable specification tests the whole problem. Nonempty finite systems also suffice as a family. [Q022](questions/Q022.md) asks whether this step always preserves the required closed R typing.

[A036](approaches/A036.md) limits the step of [Q022](questions/Q022.md) to [one call of the constant function](claims/C025.md). [Q023](questions/Q023.md) asks about moving a single final expansion past this unused binder. Exact R substitution handles matching arguments. An example rules out preserving the exact assigned type in general.

[A037](approaches/A037.md) presents the proof and example in [One unused binder](../output/pdf/one-unused-binder.pdf). [Q023](questions/Q023.md) is the remaining step. The paper proves its equivalence with the historical question. Three appendices give the inversion, reflection and transfer proofs.

[A038](approaches/A038.md) derives a [signature test](claims/C026.md) for exact restoration and the pointwise two-variable equivalence. A failed change of sort leads to an application. [Q024](questions/Q024.md) allows the application to reduce and asks whether that suffices beyond the signature test.

[A039](approaches/A039.md) proves the sufficiency proposed in [Q024](questions/Q024.md). [Two tests in one fixed system](claims/C027.md) use only R inputs. It remains open whether the second follows from the first. [Q025](questions/Q025.md) seeks one sorted product out of any possible exposures.

[A040](approaches/A040.md) answers the sufficiency question in [Q025](questions/Q025.md). For each typable application reaching a product, [one typable body](claims/C028.md) suffices, even at an unspecified type. The fixed Ω suffices for all systems. [Q026](questions/Q026.md) asks for existence and suggests working on one head contraction without prescribing a later path.

[A041](approaches/A041.md) proves that recovering any typing of any reduct after one substitution suffices. [C029](claims/C029.md) handles arbitrary additional reductions and nonconvertible function types. [Q027](questions/Q027.md) asks for an actual recovery and proposes a relation on the mismatched types.

[A042](approaches/A042.md) answers part of [Q027](questions/Q027.md). [C030](claims/C030.md) permits a change of any disjoint subterms to products of sorts. It gives immediate substitution even when a function appears twice. [Q028](questions/Q028.md) asks about arbitrary reductions to a declaration with an R sort.

[A043](approaches/A043.md) proves [C031](claims/C031.md). A declaration may be replaced by any convertible R-sorted type with no product reduct. A split into two tests isolates a potential failure where the argument and its assigned types can only reduce to applications. [Q029](questions/Q029.md) proposes to encode any substitution by changing a product declaration in just one step.

[A044](approaches/A044.md) answers [Q029](questions/Q029.md). [C032](claims/C032.md) reduces the whole historical problem to one contraction in a sorted declaration. The old type can fail even when it stays sorted. [Q030](questions/Q030.md) returns to C014 and asks whether two alternating classes of arguments can justify the application step.

[A045](approaches/A045.md) proves [C033](claims/C033.md). Failure forces an odd closed walk of single additions to admissible arguments. A colouring proves EP even with cyclic, multivalued rules. [Q031](questions/Q031.md) tests removing the axiom restriction by excluding finite product trees from any arrow.

[A046](approaches/A046.md) resolves [Q031](questions/Q031.md). [C034](claims/C034.md) proves EP when product rules alternate, with no condition on axioms. At a type reducing to a tree, the argument tests agree for every specification. [Q032](questions/Q032.md) asks about combining colours with ranks.

[A047](approaches/A047.md) gives a [short paper](../output/pdf/alternating-products.pdf) on C034 with the full substitution argument. At this stage [Q032](questions/Q032.md) and the single contraction test in [C032](claims/C032.md) remained open.

[A048](approaches/A048.md) proves [C035](claims/C035.md). A failure forces a sequence with even and odd nonempty directed walks to each next triple. The sequence need not return to its start. [Q033](questions/Q033.md) asks for actual lambdas on the walks. The maximal interval argument also suggests taking a gap of minimum rank in [Q032](questions/Q032.md).

[A049](approaches/A049.md) resolves [Q032](questions/Q032.md). By [C036](claims/C036.md) every failure requires a closed rule walk with an odd number of domain steps. [Q034](questions/Q034.md) asks whether such a walk must also reach a possible sort of an application. The one-contraction test in [C032](claims/C032.md) remains open.

[A050](approaches/A050.md) presents [C036](claims/C036.md) in a [short paper with three appendices](../output/pdf/signed-rules.pdf). An odd return is necessary for failure. [Q033](questions/Q033.md) asks what terms have to occur on the dependency walks and [Q034](questions/Q034.md) asks which sorts those walks must reach.

[A051](approaches/A051.md) answers [Q033](questions/Q033.md). The walks retain every type, and the separate first-argument criterion in [C037](claims/C037.md) admits only lower arguments after a single matched pair. [Q035](questions/Q035.md) asks whether these later arguments can be omitted. The unrestricted [one-substitution test](claims/C029.md) remains open.

[A052](approaches/A052.md) tests the identity supplied at each step. In [C038](claims/C038.md) the intended identity fails even with conversion. Another family admits it, but leaves the next visit optional. Try [Q036](questions/Q036.md), a sufficient head computation for a negative answer. The unrestricted problem still has the [single substitution formulation](claims/C029.md).

[A053](approaches/A053.md) excludes one form of a repeated open expression in [C039](claims/C039.md). The forced computation for closed inputs in [Q036](questions/Q036.md) remains open. Next test [Q037](questions/Q037.md) by induction on a finite record of direct calls. The unrestricted target remains [C029](claims/C029.md).

[A054](approaches/A054.md) resolves [Q037](questions/Q037.md) by [C040](claims/C040.md). A direct call gives a finite record stable under head steps. [Q038](questions/Q038.md) needs a typed analysis of a new identity application after substitution. On the positive side [Q034](questions/Q034.md) asks which odd returns in the product rules can matter. [C029](claims/C029.md) remains the general test.

[A056](approaches/A056.md) consolidates the [results guide](../docs/results.md) and [public papers](../README.md#working-papers). Keep the existing reading links including [two variables](../output/pdf/two-variables.pdf). Next investigate [Q034](questions/Q034.md) at a single component of the rule graph. The [general substitution test](claims/C029.md) remains open.

[A057](approaches/A057.md) proves the two alternatives in [C041](claims/C041.md). [Q034](questions/Q034.md) still permits a binder for a type variable. [Q039](questions/Q039.md) asks whether newly available arguments after a type substitution can break the test at ΠX:t.X. Compare the case of a following dependent binder. The general target stays [C029](claims/C029.md).

[A058](approaches/A058.md) publishes [the component argument](../output/pdf/component.pdf) with its [LaTeX](../paper/component.tex). Continue [Q039](questions/Q039.md) by testing whether a substitution that never supplies a lambda can enable a new head reduction. Keep [C029](claims/C029.md) as the exact general target.

[A059](approaches/A059.md) proves [C042](claims/C042.md). A failed argument test needs a domain that can reveal a product or a previous binder before instantiation. This settles the returned variable in [Q039](questions/Q039.md) and allows independent domains without product reducts. Check [Q040](questions/Q040.md) with a function argument. For [C029](claims/C029.md), also try [Q028](questions/Q028.md) at products whose sorts cannot reach an active sort. Compare the nonproduct case of [C031](claims/C031.md).

[A060](approaches/A060.md) proves [C043](claims/C043.md), a case of [C029](claims/C029.md) and [Q028](questions/Q028.md) that allows hidden products. Publish this working result in editable LaTeX with a matching PDF, direct links, clean rebuild and independent readings. For [Q041](questions/Q041.md) test a variable applied to a function in the final codomain. For [Q034](questions/Q034.md) we still need a typing below each later reduction. The universal substitution test remains open.

[A061](approaches/A061.md) publishes [Substitution at a reduced type](../output/pdf/result-family.pdf) in [editable LaTeX](../paper/result-family.tex). Require matching source, PDF, public links, a clean rebuild and a check of the claims for each update. Next investigate whether [one independent function argument](questions/Q040.md) can test an arbitrary upper list in the part of [Q034](questions/Q034.md) covered by [C043](claims/C043.md).

[A062](approaches/A062.md) proves [C044](claims/C044.md). The test in [Q042](questions/Q042.md) is a special case of [Q040](questions/Q040.md). For [Q034](questions/Q034.md) try keeping a type variable abstract while supplying a value and a separate class of arguments in an R-valid context. Test the substitution equation at a product that returns a type variable. The standing [paper requirement](#paper-publication) continues.

[A063](approaches/A063.md) resolves [Q034](questions/Q034.md) and [Q042](questions/Q042.md) by [C045](claims/C045.md). At an inert representative use arbitrary candidates for abstract variables. Elsewhere solve the signed equation. The next test is [Q043](questions/Q043.md). Compare two interpretations at typed subjects when active sorts have no product rules returning them. Publish the two-context proof in [LaTeX and PDF](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/70).

[A064](approaches/A064.md) integrates the [necessary supply conditions](claims/C046.md). Follow [Q044](questions/Q044.md) in issue 67. [A065](approaches/A065.md) integrates the [finite test](claims/C047.md). The follow-up [C053](claims/C053.md) answers [Q045](questions/Q045.md), while [C054](claims/C054.md) rules out that stream as a failing example. [A066](approaches/A066.md) verifies the import closure and replays all compiled proofs in one fresh environment.

[A067](approaches/A067.md) gives the [odd-walk paper](../output/pdf/odd-walk.pdf) and [standalone LaTeX](../paper/odd-walk.tex). [A068](approaches/A068.md) covers the other twelve standalone editions. The [paper guide](../paper/README.md) lists each build. Keep the graph condition distinct from the unrestricted historical question and the literal counterexample.

[A069](approaches/A069.md) resolves [Q043](questions/Q043.md). [C048](claims/C048.md) uses a response to a requested lambda reduct for arbitrary actual subjects. This lets us compare predicates in both directions without assuming a typed subject. At the one-sort system the response can legitimately give a product. Pursue [Q014](questions/Q014.md), [Q041](questions/Q041.md) and [the finite test](claims/C047.md) separately in issues [74](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/74), [75](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/75) and [76](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/76).

[A070](approaches/A070.md) records the [four-page paper](../output/pdf/active-results.pdf) and [source](../paper/active-results.tex) for C048. When testing a proposed obstruction require failure at every reduct. A missed exact sorting may disappear at the first contraction.

[A071](approaches/A071.md) proves [C049](claims/C049.md) with a universal ordinary substitution into any R-valid target. [A072](approaches/A072.md) combines this with C026 to obtain [C050](claims/C050.md). For [Q017](questions/Q017.md), the two-variable equivalence still needs a sorted result of f x. Try to recover it when its first product appears after a contraction and the argument declaration only reaches that domain by reduction. A successful sort change on a reduct of the assignment is sufficient. A counterexample must exclude every available choice.

[A073](approaches/A073.md) establishes [C051](claims/C051.md). Next test whether the restricted fork in C047 alone suffices in the same table, including terms using fresh sorts. Preserve the article and its editable LaTeX, independent readings and matching public PDF at each revision. [Issue 84](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/84) owns that publication.

[A074](approaches/A074.md) publishes the [four-page paper](../output/pdf/normal-domains.pdf) and [standalone LaTeX](../paper/normal-domains.tex). Use [issue 85](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/85) to track the released partial proofs and distinguish the current proposals.

## After the parallel investigations

[A075](approaches/A075.md) records the [integrated results and owners](../reviews/parallel-integration.md). [A076](approaches/A076.md) and [A077](approaches/A077.md) complete the fixed-table implication from the fork. [C060](claims/C060.md) gives the next direct attack. In [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83) the lead will test Need in a finite table with its actual context. Either produce a sorted reduct permitting the binder or exclude every possible formation. A change in the assignment alone cannot refute this. Keep [Q014](questions/Q014.md) separate. [C058](claims/C058.md) also gives the independent terminal case for nested repair.

Keep [the articles and their editable LaTeX](../paper/README.md) synchronized on public main. New working results stay in the claims and evidence until a checked article incorporates them. The later labelled-path suggestion and the [diagonal and terminal arguments](../notes/parallel-readings.md) remain outside the Lean claims.

[A078](approaches/A078.md) gives [C062](claims/C062.md) in an extension of Θ. The lead retains the underlying question in [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83). Work from the two closed products. When the contraction is in the codomain of a nested product, the dependent context must survive unchanged on reopening. Start at a left root contraction opposite a right internal contraction. A positive answer must yield the requested sort on some reduct. A negative answer must exclude them all.

[A079](approaches/A079.md) publishes the [article](../output/pdf/one-declaration.pdf) and [standalone LaTeX](../paper/one-declaration.tex) on C062. Keep both in sync. Check the old context and all possible reducts before using any example as a counterexample.

[A080](approaches/A080.md) separates the outer product rules in [C063](claims/C063.md). The lead takes [issue 90](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/90) next. Test a closed application of a function to an identity. Require only some R typing on some reduct of the first contractum. Check the effect of the extra product rule before returning to the original fork. The [six-investigation inventory](../reviews/parallel-integration.md) keeps the other owners and open cases.

[A081](approaches/A081.md) proves [C064](claims/C064.md). The lead retains the general question in [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83). When X ↠ Y the closed identity test succeeds. Test the opposite direction, Y ↠ X, without assuming that an R sorting survives this reduction. Otherwise account for both paths to the common reduct. Maintain editable LaTeX and a matching published PDF for the current paper.

[A082](approaches/A082.md) publishes the [closed identity article](../output/pdf/closed-identity.pdf) with its [editable source](../paper/closed-identity.tex). It uses the fixed fork and adds the rule (a,a,a) to the two-sort extension. The lead continues the same-subject comparison in [issue 92](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/92).

[A083](approaches/A083.md) proves the local transfer and [three common reduct criteria](claims/C065.md). The lead retains the universal question under [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83). The remaining square has incomparable endpoints despite the two single steps. Try to obtain an R-typable reduct of their displayed join by transporting proofs over both paths. An arbitrary R-typable common reduct would suffice. Requiring it below the displayed join is an additional restriction on individual witnesses.

[A084](approaches/A084.md) proves [C066](claims/C066.md). The lead retains the incomparable case under [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83). The fourth term reduces to every common reduct. Try to decrease the remaining typing obligations after substituting the mismatched argument in its second component. A reduct of that component with any R type suffices for the direct-call test. An answer for one input need not restore an exact assignment at the fourth term.

[A085](approaches/A085.md) publishes [three typed corners](../output/pdf/three-corners.pdf) with its [standalone LaTeX](../paper/three-corners.tex). Keep both in sync and retain the earlier paper URLs. The lead owns the universal fourth-corner problem under [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83). The [diagonal case](questions/Q014.md) remains a separate investigation.

[A086](approaches/A086.md) proves [C067](claims/C067.md). The lead retains [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83). In Ω seek an R-typable reduct of h a b[a/x] by separating the reductions of a that are needed to type h a from those needed for the body. Check for a genuine decrease when the substituted expression is a function. The two disjoint steps by themselves give no such measure. Keep [Q014](questions/Q014.md) separate. The [three-corner article](../output/pdf/three-corners.pdf) covers C066. Preserve its [editable LaTeX](../paper/three-corners.tex) and publish any revision with a matching PDF.

[A087](approaches/A087.md) proves [C068](claims/C068.md). For a failure in the restricted Ω test, W has sort e but none of its product reducts can have any R type. The first product has an unused binder and the body has a sorted one-step predecessor. Try to recover one reduct of that body, preserving the actual preceding context of [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83). The lead owns this universal question. The diagonal investigation [issue 74](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/74) keeps the one-sort problem. These tests settle neither one. The separate article task [issue 97](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/97) requires editable LaTeX and a matching PDF.

[A088](approaches/A088.md) publishes the [five-node paper](../output/pdf/five-nodes.pdf) with [standalone LaTeX](../paper/five-nodes.tex). Keep the PDF and source together. This verifies the fixed-subject part of [the diagonal proposal](../notes/parallel-readings.md#five-nodes-and-a-dependent-change). Other changes of declarations remain provisional. The lead retains the unrestricted test under [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83). Preserve the preceding context when seeking a typable reduct of the first exposed codomain. The one-sort question under [issue 74](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/74) remains separate.

## Actual arguments and a normal assignment

[A089](approaches/A089.md) through [A092](approaches/A092.md) give [C069](claims/C069.md) through [C072](claims/C072.md). The lead retains the universal question. Try to recover the sort needed to form the body of the seven-node application. A join of the two input types already occurs in one step on each side. Do not assume preservation of a sort under changing the subject. In [Q041](questions/Q041.md), the terminal investigator retains the application case. Track the actual argument through the earlier R derivation. Testing all ordinary arguments alone would require EP already in the bare example. [Owners and earlier proposals](../reviews/parallel-integration.md#14-december-follow-up).

[A093](approaches/A093.md) publishes the [seven-node working paper](../output/pdf/seven-nodes.pdf) and [editable source](../paper/seven-nodes.tex). Preserve the paired files, direct links, independent review and the distinction between C047 and the conditional bound for ★. Seek a typed reduct in the restricted five-node premise of Lemma 2. A further reduction of the subject does not change the historical target.

[A094](approaches/A094.md) proves [C073](claims/C073.md) for the single surviving argument in [Q041](questions/Q041.md). [Issue 75](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/75) retains the nested tests. Next isolate the first surviving applied occurrence. At h (z ★) the erasure proof cannot be used on z ★. The lead retains the separate universal question about a typed reduct of J. Keep editable LaTeX and matching PDFs for all papers. The seven-node paper predates C073.

[A095](approaches/A095.md) publishes [the new working paper](../output/pdf/one-survivor.pdf) and [standalone LaTeX](../paper/one-survivor.tex). Preserve both on revision. A surviving application z ★ is the next test for [issue 75](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/75). The lead retains the universal problem, including the unbounded prefix of [C068](claims/C068.md).

[A096](approaches/A096.md) establishes [C074](claims/C074.md). The lead retains the universal problem in [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83). Both raw path restrictions hold for a successful call on an open variable. Use the actual argument typing to test repairs in that case. The [terminal investigator](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/75) retains arbitrary applied and dependent cases. Preserve each paper as standalone LaTeX and a matching PDF.

[A097](approaches/A097.md) gives the [paper on C074](../output/pdf/retained-arguments.pdf) and [editable source](../paper/retained-arguments.tex). Keep these together. The lead's next test in [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83) allows earlier variables to be renamed while later binders are instantiated. Check this on the open example in the article and against [C011](claims/C011.md). The arbitrary substitutions of C011 are a separate obligation.

[A098](approaches/A098.md) proves [C075](claims/C075.md) with a separate barrier even for a closed, strongly normalizing annotation. The lead retains the universal question under the three exclusions in [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83). Test whether the codomains assigned at successive applications can be repaired before encountering another lambda. Keep the one-sort test separate and preserve the existing terminal work. Publish the open-domain result as editable mathematical LaTeX with a matching PDF, direct links and independent verification.

[A099](approaches/A099.md) publishes [the reduced argument test](../output/pdf/reduced-argument.pdf) and [editable source](../paper/reduced-argument.tex). Preserve both on revision. In [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83) the lead will test whether a product codomain can use the level-zero relation in its extended context when actual arguments stay variables. [C055](claims/C055.md) already handles abstraction bodies headed by unaffected variables. Check the case with a changed head. The three exclusions in C075 have not settled historical EP.

[A100](approaches/A100.md) proves [C076](claims/C076.md). The lead retains [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83). Test whether a literal sort, then a non-lambda argument with no distinct reduct, preserves the needed codomain change. A closed sorted argument alone is insufficient. The [one-sort question](questions/Q014.md) and the universal question remain distinct. Prepare the new application result as editable, standalone mathematical LaTeX with a matching PDF and checks. Retain the existing paper URLs.

[A101](approaches/A101.md) publishes the [variable example and the closed product obstruction](../output/pdf/tracked-applications.pdf) with [editable standalone source](../paper/tracked-applications.tex). Preserve both on revision. In [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83) check which arguments preserve the change after later substitutions, starting with the literal sort. A successful extension would still require a suitable proof in each affected body.

[A102](approaches/A102.md) proves [C077](claims/C077.md). The lead retains [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83). If the argument has a W₀ path to a stationary term without an outer lambda, test whether a sequence of changes suffices for the actual application and its enclosing lambda. Check the closed normal lambda obstruction for the sequence as well. Include C077 in a checked LaTeX appendix to the application paper and keep the existing URL and all qualifications.

[A103](approaches/A103.md) adds the [two appendices](../output/pdf/tracked-applications.pdf) and keeps the [standalone source](../paper/tracked-applications.tex). The lead retains [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83). Check whether allowing a sequence of changes handles arguments which can reach the new class. Keep a distinction between getting any typable reduct and tracking the original assignment. Preserve the four-page core and the two appendices on future revisions.

[A104](approaches/A104.md) proves [C078](claims/C078.md) and preserves the earlier six pages in the [standalone LaTeX](../paper/tracked-applications.tex) and [PDF](../output/pdf/tracked-applications.pdf). Keep them synchronized. The lead retains [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83). When tracking fails, test whether the application has a suitably sorted assignment for the enclosing lambda. Start with an argument typed at a W₀ reduct of a sorted product domain. Track the specific input sorts under multiple product rules.

[A105](approaches/A105.md) proves [C079](claims/C079.md). Keep the [standalone LaTeX](../paper/sorted-body.tex) and [four-page core](../output/pdf/sorted-body.pdf) together. The lead retains [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83). Check the restriction on maps after replacing one fresh variable by a closed identity in [issue 115](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/115). Distinguish transporting a body proof already available before the map from proving substitution for bodies first typed after it. The target is still a typed reduct of J, with no tracking requirement.

[A106](approaches/A106.md) proves [C080](claims/C080.md) under [issue 115](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/115). Maintain the [editable source](../paper/sorted-body.tex) and [matching PDF](../output/pdf/sorted-body.pdf) including Appendix A. The lead retains [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83). For a newly exposed product, try to type one reduct of its codomain. An earlier body cannot account for the five-node test, even up to conversion. Check the new body directly. [A provisional test with one or two arguments](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83#issuecomment-7688918126) replaces the identity by a normal function. Keep [Q014](questions/Q014.md) separate.

[A107](approaches/A107.md) establishes [C081](claims/C081.md) in [issue 116](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/116). Publish the [editable article](../paper/finite-plans.tex) and [matching PDF with Appendix A](../output/pdf/finite-plans.pdf) together. For [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83), test whether any family can force repeated visits to a product with a bound head and an identity argument. Distinguish the visible identity of [C018](claims/C018.md) from returning an older variable in [C047](claims/C047.md). The prefix can grow. An exact cycle or finite list of literal requests is impossible. A bound on essential declarations would need its own proof. Keep [Q014](questions/Q014.md) separate.

[A108](approaches/A108.md) proves [C082](claims/C082.md) under [issue 117](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/117). Keep Appendix B in the [standalone article](../paper/finite-plans.tex) and [matching PDF](../output/pdf/finite-plans.pdf). The lead retains [issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83). Test a locally bound variable with no arguments by keeping its exact declaration. To remove it from the list of possible obstructions, track which sort pairs allow this choice and whether earlier plans survive the new context. Keep [Q014](questions/Q014.md) separate. The two short assignments remain possible individual failures.
