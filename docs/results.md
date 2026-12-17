# Results, limits and open tests

**Historical expansion postponement fails in the one-sort system** with ★ : ★ and (★, ★, ★). The [closed product M](../notes/2026-12-16-independent-test-of-the-paired-return.md#the-two-sides-of-the-construction) has ordinary type ★ in the empty context. No β-reduct of M, including M itself, has any reduction-only type. Read the [self-contained paper (PDF)](../output/pdf/paired-return.pdf) ([LaTeX](../paper/paired-return.tex)), [paper review](../reviews/paired-return-paper.md), and [prior-work survey](../notes/paired-return-prior-work.md).

Ordinary typing (D) allows conversion. Reduction-only typing (R) can reduce an assigned type. Both [historical endings](../formal/FrontierResearch/Rules.lean#L90-L93) need an R typing of the same subject. In the expansion case the requested type A must also have an R sort and reduce to the assigned type B. The proof uses the [product premise of abstraction](../formal/FrontierResearch/Rules.lean#L76-L77). It leaves classification-based abstraction outside its scope.

## Check the result

From the repository root with Python 3.12 and Lean 4.33.1 on PATH, run

```sh
LEAN_NUM_THREADS=1 python3.12 -B experiments/paired-return-independent/replay.py
LEAN_NUM_THREADS=1 python3.12 -B experiments/paired-return-short/probe.py
```

- **Construction.** The [original proposal](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7756793530) adapts the [C018 loop](../research/claims/C018.md). The [independent proof](../notes/2026-12-16-independent-test-of-the-paired-return.md#provenance-and-scope) checks ordinary typing and excludes every possible R assignment by strict descent.
- **Evidence.** The [driver](../experiments/paired-return-independent/replay.py) rebuilds ten imports and sends the proof through stdin. Compare the [hashes and statements](../notes/2026-12-16-independent-test-of-the-paired-return.md#evidence) and [integration report](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/139#issuecomment-7757924371). All seven axiom reports list only `propext` and `Quot.sound`. The [repository checks and E001](../README.md#reproduce-the-checks) have separate verdicts.
- **Review.** The [historical audit](../reviews/paired-return-audit.md) covers the traditional rule and descent under arbitrary reductions. The [shorter witness](../notes/paired-return-short.md) has its own Lean test. The [certificate comparison](../reviews/paired-return-simplification.md) records the original signatures and axiom reports. The [self-contained paper](../output/pdf/paired-return.pdf) has a [clean-room mathematical and Lean-comparison review](../reviews/paired-return-paper.md), and the [prior-work survey](../notes/paired-return-prior-work.md) records literature coverage and gated sources. External review and priority remain open.

## Reading the earlier results

The [research guide](research-guide.md) collects the 26 earlier papers. The [archive](branch-audit.md) preserves the original research snapshots.

A universal test proved equivalent to historical EP also fails. That implication can establish existence without identifying a concrete input for each test. The [consequences for C088, C089 and C092](../notes/2026-12-16-independent-test-of-the-paired-return.md#consequences-for-the-earlier-tests) include a permanent loss at some round **at least six**. Failure at exactly round six is a separate question. Positive results under extra hypotheses still apply.

[Printed and historical rules](#two-directions-for-the-last-rule) · [Positive cases](#systems-where-postponement-holds) · [Limits of earlier arguments](#limits-of-proposed-examples-and-inductions) · [Branch audit](branch-audit.md)

<details>
<summary>Earlier papers and reviews · publication frozen</summary>

[Seven nodes](../output/pdf/seven-nodes.pdf) · [Five nodes](../output/pdf/five-nodes.pdf) · [Three typed corners](../output/pdf/three-corners.pdf) · [Closed identity](../output/pdf/closed-identity.pdf) · [One declaration](../output/pdf/one-declaration.pdf) · [Normal domains](../output/pdf/normal-domains.pdf) · [Active sorts](../output/pdf/active-results.pdf) · [Odd-walk paper](../output/pdf/odd-walk.pdf) · [Substitution paper](../output/pdf/result-family.pdf) · [Component paper](../output/pdf/component.pdf) · [Parity paper](../output/pdf/signed-rules.pdf) · [All papers](research-guide.md#working-papers) · [Rules](../research/problem.md) · [Status](../STATE.md) · [Sources](../sources/README.md)

[Active sorts review](../reviews/active-results.md) · [Odd-walk review](../reviews/odd-walk-paper.md) · [Edition checks](../reviews/editions.md) · [Archived build instructions](../paper/README.md#build-the-papers)

</details>

### Earlier reductions and conditional bounds

**[One surviving argument](../research/claims/C073.md).** The substitution and context conclusions hold for A ↠ Πz:C.h z with C lambda-free in systems satisfying Reforms. A second proof covers domains ending in a variable, application or isolated sort in arbitrary systems. [Negative control](../formal/FrontierResearch/MarkedStopControl.lean#L108-L127) · [Scope](../reviews/marked-stop.md)

**[A seven-node test](../research/claims/C070.md).** In Ω the normal result of one identity contraction tests universal EP. It can be the [unique assignment of f g](../research/claims/C071.md) even when the function already has a product type. The lower bound for sorted subjects requires Reforms. The [new substitution proof](../research/claims/C069.md) avoids sorting every change immediately. Its [limit](../research/claims/C072.md) already appears at Πf:e.h f. [Article](../paper/seven-nodes.tex) · [Checks](../reviews/seven-checks.md)

**[A five-node test](../research/claims/C068.md).** The normal subject λd:e.g e in Ω tests EP for all systems. The same expression with ★ tests one-sort EP. In the second case a negative answer would give a smallest subject lacking any R type in an R-valid context. [Paper and checks](../reviews/five-nodes.md) · [Conditional minimum](../formal/FrontierResearch/SortArgumentFixed.lean#L48-L66) · [Positive class and checks](../reviews/sort-argument.md)

**[Disjoint contractions](../research/claims/C067.md).** One step changes the domain, the other the body. For this family, an R typing anywhere below their common fourth product suffices to type that product itself at e. The two side typings are required. [Review and control](../reviews/disjoint-products.md)

**[Three typed corners](../research/claims/C066.md).** The two one-step reducts have the same R sort as the original term. Finding any common reduct with an R typing tests historical postponement. A strict mismatch passes and an untyped diamond fails. [Proof and checks](../reviews/typed-diamond.md)

**[Typable common reducts](../research/claims/C065.md).** The equivalent test asks for an R-typable common reduct of two convertible closed R-typable terms, with an arbitrary returned type. A proof in one fixed system suffices. The test can be restricted to two incomparable products. [Checked cases](../reviews/same-subject.md)

**[One closed call](../research/claims/C064.md).** The argument is an identity. In a fixed system the question is whether any R typing remains possible after the call contracts. For this shape, success on any reduct after the first step also gives success at the exact first contractum. [Checks](../reviews/closed-identity.md)

**[Outer product rules](../research/claims/C063.md).** One formation works immediately. The other two reduce the question to their bodies. In the e against q case a possible failure has a used, unmatched argument. [Controls and review](../reviews/outer-rules.md)

**[One declaration](../research/claims/C062.md).** Extending Θ by two sorts allows a single variable in the context of a fixed normal subject. A closed two-lambda term with varying annotation gives another equivalent question. [Proof and limits](../reviews/singleton.md)

**[Three nodes](../research/claims/C054.md) and [seven nodes](../research/claims/C060.md).** The former counts a fixed subject. The latter counts the unique product exposed in a restricted test for its declaration. Either universal test is equivalent to historical EP. The second test can still involve arbitrary finite tables, even with every earlier declaration successful.

[Blocked supplies](../research/claims/C052.md) · [One supplier](../research/claims/C061.md) · [Infinite visits](../research/claims/C053.md) · [Substitution plans](../research/claims/C055.md) · [One lambda](../research/claims/C056.md) · [Nested lambdas](../research/claims/C058.md) · [Fork in the extension](../research/claims/C057.md) · [Inert inputs](../research/claims/C059.md) · [Evidence](../reviews/parallel-integration.md)

**[Active sorts and product results](../research/claims/C048.md).** The active sort reached from an odd return must itself occur as a product result in each finite table supporting a failure. Two sorted representatives can differ, yet give the same membership test. [Lean](../formal/FrontierResearch/InertModel/Quiet.lean#L24-L58) · [Example](../formal/FrontierResearch/InertModel/LeafTest.lean#L24-L66) · [Checks](../reviews/leaf.md)

**[Normal test domains](../research/claims/C051.md).** An auxiliary lambda-free domain can be chosen so that every R sort it has transfers to the original domain. With [two additional rules or a fallback](../formal/FrontierResearch/NormalDomain.lean#L182-L224) the two-variable test suffices in the same table. [Four equivalent tests under a partial column](../formal/FrontierResearch/DomainTable.lean#L81-L93) · [Controls](../formal/FrontierResearch/DomainTest.lean) · [Review](../reviews/normal-domain.md)

**[Two tests for a change of sort](../research/claims/C050.md).** [C049](../research/claims/C049.md) detects when every reduct lacks a required R sort. Combined with the previous trace at the original term it gives a weaker condition under which the [two-variable test](../research/claims/C019.md) is equivalent to historical EP in a fixed specification. [Proof in Lean](../formal/FrontierResearch/PairedFit.lean#L9-L31) · [Strictness](../formal/FrontierResearch/PairedFit.lean#L34-L100) · [Reviews](../reviews/paired-fit.md)

**[Odd walks and reachable applications](../research/claims/C045.md).** Historical EP holds whenever no odd closed rule walk reaches an active sort. Interpret a variable before substitution, allowing it to stand for a product. A separate parity argument handles the other types. [Lean theorem](../formal/FrontierResearch/InertModel/Quiet.lean#L72-L77) · [Example needing the last step](../formal/FrontierResearch/InertModel/Example.lean#L56-L105) · [Review](../reviews/inert-model.md) · [Stronger result](../research/claims/C048.md)

**[If historical EP fails](../research/claims/C047.md)** then a two-variable call in a finite extension has just one possible R assignment, normal and of size five, with no R sort. This is a conditional existence result. [Lean](../formal/FrontierResearch/PairWitness/Finite.lean#L72-L79) · [Full proof](../notes/pair-witness.md) · [Inconclusive diagnostic](../experiments/records/E001.md)

**[Identity arguments](../research/claims/C046.md)** give two necessary conditions for infinite paths. Counting every supply fails on a typed loop. The restricted visit bound and the separate many-wrapper argument have different scopes. [Proof](../notes/wrapped-calls.md) · [Lean](../formal/FrontierResearch/WrappedCalls/Chain.lean#L44-L65) · [Review](../reviews/wrapped-calls.md)

## Two directions for the last rule

**The two counterexamples have different roles.** The [printed rule](https://tlca.di.unito.it/opltlca/problem23.pdf) sorts the old type and reduces it to the new one. [Pollack and Poll](../sources/README.md) require the new type to be sorted and to reduce to the old one.

Take two sorts o and i. Allow only o:o and the product rule (o,o,i). Declare x:o. Ordinary conversion gives x the type (λy:o.y) o. One historical expansion also works here. The [closed product](../notes/2026-12-16-independent-test-of-the-paired-return.md) excludes that possibility. The printed rules can only give x the type o. [Lean example](../formal/FrontierResearch/Functions.lean#L201-L229)

## Systems where postponement holds

**[Where the odd return must go](../research/claims/C041.md).** Failure requires an odd return at a sort t with an axiom t:u. Either u occurs as a codomain sort or u is a domain sort in a rule whose result and codomain are mutually reachable with t. This decides an [example where a reachable application sort has no path back](../formal/FrontierResearch/ComponentTest.lean#L7-L65). [A type variable may become a product](../research/questions/Q039.md).

**[Tracing a failed argument test](../research/claims/C042.md).** At any gap, following product codomains before substitution reveals a domain reducing to a product or to one of the variables bound earlier. Upper and lower tests therefore agree at every representative of ΠX:t.X and also with [independent nonproduct domains](../formal/FrontierResearch/FreshDomain.lean#L99-L114). [One functional argument](../research/questions/Q040.md) remains a separate question.

**[Retyping a substitution](../research/claims/C043.md).** If every result of a list of ordinary arguments after a typed variable map has a lambda-free reduct, both the exact substituted term and the body under a changed sorted declaration have R typings below their former types. The first conclusion needs no sorting of the supplied assignment. See [the hypotheses](../formal/FrontierResearch/BareResult.lean#L78-L143) and [the sort and arrow cases](../formal/FrontierResearch/FamilyRoute.lean#L12-L91). A failed test of this condition need not cause a failure of postponement.

**[A failure needs an odd closed walk](../research/claims/C036.md)** in every finite subtable supporting the failing judgment. Start at a product’s result sort. Move to either input. Count only moves to the domain. If every return to the start has even count, historical postponement holds, with arbitrary axioms. The converse fails even for simple types. [Proof](../formal/FrontierResearch/SignedRules.lean#L20-L73) · [Examples](../formal/FrontierResearch/SignedTest.lean)

**[Alternating product rules suffice](../research/claims/C034.md)** with arbitrary axioms. Colour the sorts red or blue. Each product must have its codomain's colour and the opposite colour to its domain. A single type can have sorts of both colours. This test misses the rule (★,★,★). [Paper](../output/pdf/alternating-products.pdf) · [Paper review](../reviews/alternating-paper.md) · [Proof review](../reviews/tree-colour.md) · [Lean theorem](../formal/FrontierResearch/RuleColour.lean#L63-L76) · [Two-sort example](../formal/FrontierResearch/ColourConflictTest.lean#L8-L55)

**[A rank condition](../research/claims/C014.md).** Assign a natural number to each sort. For every product rule (s,t,u), require rank(s) &lt; rank(u) and rank(t) ≤ rank(u). Then historical postponement holds. This covers functions that take functions as arguments. A single type can have several sorts. [Lean proof](../formal/FrontierResearch/Ranks.lean)

**[A simple special case](../research/claims/C013.md).** Historical postponement holds if no result sort of a product rule occurs as a domain sort of any product rule. The two-sort example above satisfies this condition.

**[The weakly normalizing case](../output/pdf/stored-codomain.pdf).** If every legal expression has a β-normal form, historical EP follows by retaining the result type inside each lambda. [Our Lean proof](../formal/FrontierResearch/Intrinsic.lean) starts from strong normalization of terms with binary marks. [Villatoro's Theorem 5.3](https://hexagonmath.org/pdf/2612.00215v1#page=12) supplies that premise. This gives an alternative proof of part of Poll's stated result. [Full argument](../research/claims/C017.md) · [Proof review](../reviews/marks.md) · [Paper review](../reviews/marks-paper.md)

## What a failure would require

**[One independent function argument](../research/claims/C044.md)** suffices to detect any failure in the class of specifications where no odd closed walk can reach an active sort. Use an enlargement with two fresh sorts. It suffices to test whether the upper and lower classes agree at a particular term λY:o.λf:T.h Y (f a₁ … aₖ). This holds for T = A → A at a free variable A. [C045](../research/claims/C045.md) now settles [this test](../research/questions/Q042.md) for every tight pair. [Lean proof](../formal/FrontierResearch/WrapTable.lean#L183-L199) · [Controls](../formal/FrontierResearch/WrapTest.lean) · [Review](../reviews/wrap-gap.md)

**[Two typed lambdas suffice to witness a failed test](../research/claims/C037.md)** if historical postponement fails. Both pass all tests using the lower class of arguments. Giving the second to the first at its exact annotation suffices to make a test fail, possibly after more lower arguments. Both the call and its immediate contractum have reduction-only proofs. The argument walks can use lambda introductions at every vertex. [Lean proof](../formal/FrontierResearch/FirstGap.lean#L71-L125) · [Walks](../formal/FrontierResearch/GapWalk.lean#L63-L90) · [Review](../reviews/lambda-gap.md)

**[Every failure forces repeated forward walks](../research/claims/C035.md)** in the argument tests. Each triple in a sequence reaches the next by both an odd and an even number of forward steps. Both lengths are positive. This need not give a directed cycle. [Lean proof](../formal/FrontierResearch/Directed.lean#L94-L120) · [Examples](../formal/FrontierResearch/DirectedTest.lean)

**[Any failure forces a finite odd walk](../research/claims/C033.md)** among tests on typed arguments. Each step records an argument whose admission changes a test. The walk may traverse an arrow in either direction. [Lean proof](../formal/FrontierResearch/OddWalk.lean#L72-L90)

**[No fixed depth suffices](../research/claims/C020.md).** For every n, two declarations force the sorting of any result of f x to visit at least n lambda result types on a single branch. In each example n visits suffice. [The infinite case](../research/questions/Q018.md) would need one fixed input. [A longer call](../research/claims/C021.md) that also [accepts the identity](../research/claims/C022.md) at the matching position requires a type with no normal form.

[Typing one particular cycle](../research/claims/C023.md) would give a fixed point operator for every type in ★:★. At the target ★, postponement for that cycle is equivalent to postponement for two smaller inputs. Whether the cycle can be typed is open.

## Limits of proposed examples and inductions

**[Direct calls cannot force an infinite chain](../research/claims/C040.md)** in an ordinarily typed term. Stop head evaluation at the first product. Choose any lambda inside that product whose body applies its bound variable directly. Count calls inside annotations, under further binders or at the start of a longer application. Continue at the chosen lambda’s annotation. These choices must end. Putting an identity around that variable leaves [an open case](../research/questions/Q038.md). [Lean proof](../formal/FrontierResearch/DirectDemand.lean#L90-L137) · [Controls](../formal/FrontierResearch/DemandTest.lean) · [Review](../reviews/direct-demand.md)

**[One repeated open expression cannot force the next call](../research/claims/C039.md)** by replacing parameters p with G p and evaluating only at the head. Ordinary typing of the product reached suffices. Allowing even one reduction under a product breaks the argument. [Lean proof](../formal/FrontierResearch/HeadFrame.lean#L247-L262) · [Tests](../formal/FrontierResearch/CastHead.lean) · [Review](../reviews/cast-head.md)

**[Two looping types can agree at every finite depth of a product test](../research/claims/C038.md)** and still fail conversion. In one family the required identity argument never types. A second family accepts it. This eliminates a proposed counterexample to postponement. [Lean tests](../formal/FrontierResearch/TwinTest.lean) · [Review](../reviews/twin-stream.md)

**[Why the same induction can fail](../research/claims/C018.md).** A closed identity in ★:★ needs no expansion. Yet visiting all possible reductions of its stored result type permits infinite descent for every decoration. [Lean obstruction](../formal/FrontierResearch/LoopTest.lean)

[Why the transfer needs care](../research/claims/C016.md). In a system with 0 : 0 and 0 : 1, erasing sort names permits an extra product type. Restoring its exact shape fails even though postponement holds.

## Substitution and changes of context

**[One substitution suffices](../research/claims/C029.md).** Suppose b is typable under x:A and a is typable at a type convertible to A, both by reductions alone. Does b[a/x] have any reduct typable at any type by reductions alone? [Lean proves the equivalence](../formal/FrontierResearch/RootSubst.lean#L34-L41) to universal postponement, even if we ask only in Ω. The universal [substitution test](../research/questions/Q027.md) fails.

**[A case where substitution works](../research/claims/C030.md).** Suppose x has declared type A. Replace parts of A by products of sorts to which they reduce, leaving the rest unchanged. If the argument has this new type by reductions alone, the substituted body itself has a type by reductions alone. [Lean proof](../formal/FrontierResearch/ChangeSubst.lean#L119-L158) · [A limit of this test](../formal/FrontierResearch/ChangeTest.lean#L68-L83)

**[Changing a declaration](../research/claims/C031.md).** Suppose two convertible declarations each have a sort by reductions alone. If the new declaration cannot reduce to a product, the body stays typable without changing it. [Lean also proves exact substitution](../formal/FrontierResearch/NeutralSubst.lean#L88-L108) in this case.

**[One contraction in one declaration](../research/claims/C032.md)** suffices to test the full historical question. Change g's type from Πz:A.h z ((λx:A.b) z) to Πz:A.h z b[z/x]. If λd:e.g a had a type before, does any reduct have any type after the change? Both declarations have sort e by reductions alone. [Lean equivalence](../formal/FrontierResearch/ContextForce.lean#L120-L160) · [Why the old type can fail](../formal/FrontierResearch/ContextTest.lean#L56-L72)

**[One typable product body suffices](../research/claims/C028.md).** Suppose f a has a type by reductions alone and can reduce to a product. Can it reach at least one product Πx:X.Y where Y has some type by reductions alone under x:X? [Lean proves](../formal/FrontierResearch/HeadTable.lean#L78-L85) this is equivalent to historical EP across all specifications, even if we ask the question in just one fixed system. [Original product-body question](../research/questions/Q026.md).

**[It suffices to check the first argument of a constant function](../research/claims/C025.md).** Suppose (λz:B.λd:s.z) b has type T by reductions alone. Can we give λd:s.b a type below T by reductions alone? [Original constant-function test](../research/questions/Q023.md). The [Lean equivalence](../formal/FrontierResearch/ConstantTable.lean) needs only one fixed system. An example shows why keeping T exactly can fail. [One unused binder](../output/pdf/one-unused-binder.pdf) · [Paper review](../reviews/constant-paper.md)

**[A single contraction tests every specification](../research/claims/C024.md).** In one fixed system let e:e. The closed term (λz:e.e) K reduces to e in one step. If it has type e by reductions alone, must it keep that typing after one contraction inside K? [Lean proves](../formal/FrontierResearch/UniversalTest.lean) this is equivalent to historical EP across all specifications. [Internal step](../research/questions/Q022.md). It also suffices to settle all finite systems.

## Testing particular systems

**[A test using only f x](../output/pdf/two-variables.pdf).** Declare x and f with types formed independently in the same context. If f x can be typed using only reductions, can it always be given some type that itself has a sort using only reductions? Across all specifications, [Lean proves](../formal/FrontierResearch/PairTest.lean) that this question is equivalent to historical postponement. [Exact existence question](../research/questions/Q017.md).

**[Two tests in one system](../research/claims/C027.md).** For every individual specification the f x test together with a test for changing sorts is equivalent to EP. The second test compares two applications or an application and a product. Its input terms have different sorts. Both tests use only reduction-only typing.

**[Where a change of sort can fail](../research/claims/C026.md).** A failure to give a term the sort of a convertible term leads to an application. This gives a test on the rules. For systems passing it, the two-variable criterion works within that very system, and EP for ★:★ would suffice. The test includes some systems that have multiple sorts for one term and lack some product rules.

**[When one sort suffices](../output/pdf/one-sort.pdf).** Proving historical postponement for ★:★ with the single rule (★,★,★) would settle it for every functional system. It would also settle every system allowing a product for each pair of sorts. The counterexample directly settles [the one-sort case](../research/questions/Q014.md) negatively. [Lean proof](../formal/FrontierResearch/Reflection.lean) · [Full argument](../research/claims/C015.md) · [Paper review](../reviews/sorts-paper.md)

## Earlier equivalent tests and their limits

**[Giving a lambda its exact argument](../research/claims/C013.md).** Pass one lambda to another at the exact type written on the binder. Substitution works immediately. After any further reductions of the resulting body, can we reduce a little more and type it without expansion at a reduct of its original type? A positive answer for all such calls proves historical postponement. One counterexample refutes it.

[Passing one lambda to another and proof appendices](../output/pdf/passing-a-lambda.pdf) · [One open call tests cofinality](../output/pdf/one-open-call.pdf) · [One test for expansion postponement](../output/pdf/parallel-development.pdf) · [One codomain for two premises](../output/pdf/one-codomain.pdf) · [Printed rule proof](../research/claims/C001.md)

**[One identity call tests which reductions a proof can follow](../research/claims/C011.md).** Under the closure laws in the paper, handling this call forces the chosen paths to reach a further reduct of every requested term. This approach also needs those paths to preserve product formation. If Πx:A.B is sorted without expansion and B moves to C along a chosen path, can we also sort Πx:A.C without expansion? [The typed version](../research/claims/C012.md) uses an extra argument that disappears.

**[An exact type to test](../research/claims/C008.md).** A number k attached to a reduction-only proof determines a single judgment. Develop its term once and its assigned type 1+k times, leaving the context fixed. Historical postponement is equivalent to every such judgment being derivable without expansion. The [product step](../research/questions/Q007.md) is itself equivalent to EP.

**[One complete development of a lambda suffices as a test](../research/claims/C006.md).** Start with a lambda typed without expansion. Reduce a suffix of the context, checking each new declaration. Contract the redexes already present in the annotation and body in parallel. Can any further reduct of this lambda be typed without expansion at a reduct of the original product? [Development test](../research/questions/Q005.md).

A closed example needs two rounds on its type even though its term finishes in one round. [The exact delay can be any natural number](../research/claims/C007.md). Each example succeeds after finitely many rounds.

**[Testing a lambda applied to one argument](../research/claims/C005.md).** Suppose (λx:A.b) a has type T without expansion. Substitute a for x and reduce as far as you like. Can you always reduce a little further, possibly zero steps, to a term typable without expansion at some reduct of T? The context stays fixed. [Direct-call test](../research/questions/Q004.md).

[The application test](../research/claims/C004.md) is equivalent to historical EP. Take an application typed at a sort without expansion. Reduce it and optionally reduce a suffix of the context, checking each new declaration without expansion. Can some further reduct still be typed at the original sort without expansion? [Application test](../research/questions/Q003.md).

[One codomain for both premises](../research/claims/C002.md). Suppose a function body has type B, but removing expansions gives it a reduced type C. Can we choose a type convertible to B that works for both the body and its dependent function type, without any expansion? The [shared codomain condition](../research/questions/Q002.md) cannot hold universally.
