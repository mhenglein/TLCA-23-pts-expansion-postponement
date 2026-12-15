# Recovery under further contractions

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7750439385) · [Historical problem](../research/problem.md)

**Conditional result.** If historical EP fails, actual matching R replies can be used before every head contraction on a path of failed tests. Infinitely many supplies must contribute copies of a lambda to infinitely many later failures. [An equivalent test](#eighth-test-return-to-closed-normal-syntax) uses closed normal projections with recovery at every position of every further reduct. The remaining issue is substitution of the last projection. Historical EP is open.

## Plan

[The preceding path](2026-12-15-recovery-at-every-supplied-argument.md) gives positional recovery at every actual but does not keep that property on reducing the actual to match a binder exactly. Test two stronger properties. First require positional recovery after all subsequent contractions. Then let an expression reach that condition by a preliminary reduction. Try to descend a failure with R-matched arguments, even where the enclosing application already has a cofinal supply of replies. Check the order of quantifiers over local declarations and replies. Test application of a neutral, repetition on finite syntax, the ambiguity of sorts, [C018](../research/claims/C018.md), [C089](../research/claims/C089.md) and [the paired binders](2026-12-14-head-test-limit.md). Pivot within eight unsuccessful tests.

## First test. Make the condition independent of proof choices

Work in any fixed pure type system. D and R are the ordinary and reduction-only judgments. Write ↠ for compatible reduction. Use the [syntax with saved returns](2026-12-15-recurrent-arguments-in-a-failed-typing.md#first-test-start-with-a-genuine-failure). In this note mark **each written sort occurrence** by the axiom used there, and each product and lambda by its product rule, including all three sorts. Use the choices before conversions, and keep the fields of a lambda's actual introduction, including the saved assignment of its body. Do this also within the saved fields. Application and variable nodes require no additional data. Contexts and the assignments in the typing rules are still plain expressions. Erasure deletes the marks and the extra fields.

This finite syntax has the same decorated subject reduction, lifting and confluence as in the cited argument. The marks always travel with the node. Substitution replaces a variable by the marked actual, converting its assignment at the use if needed. At a contraction the new subject comes from the body, and at a retained constructor the very same axiom or formation rule serves. The triangle proof on raw syntax just matches identical marks at retained constructors.

**Uniqueness at the positions.** Over pointwise convertible ordinary contexts, two supported derivations of the same marked subject have convertible assignments at every corresponding position. At a variable use the two declarations. At a sort or product use the indicated output and at a lambda the written domain and saved return. At an application the operator assignments are convertible by induction. The two products used thus give convertible returns by injectivity. Instantiate at the same operand. Ordinary final conversions only compose the comparisons. At a binder the extended contexts remain pointwise convertible. This proof would not follow merely from erasing all marks in a nonfunctional specification.

## Second test. Which contexts must be fixed?

Keep a fixed R-valid Γ and a **formal** telescope Δ over Γ. Its declarations have ordinary sortings in their preceding contexts. Say the state has support if some R-valid Γ,Δ′ uses the same names with pointwise convertible declarations. Test the marked expression t using an ordinary derivation over Γ,Δ. Any such Γ,Δ′ admits its transported derivation by ordinary conversion. The assigned type T at the root is fixed up to conversion.

Use these predicates on the marked syntax.

* P(t) requires [positional recovery](2026-12-15-recovery-at-every-supplied-argument.md#first-test-keep-a-recovery-condition-at-all-original-positions) in **every** such Γ,Δ′. Thus at every position and every R-valid convertible choice of the additional enclosing declarations, each reduct of the plain subject admits a further reduct R-typed below the position's assignment. Call that last condition H. Conversion of the assignment preserves H by confluence.
* Q(t) means P(u) for **every** marked t ↠ u.
* S(t) means Q(u) for **some** marked t ↠ u.

In all three cases Γ,Δ are the parameters. In S the witness u is chosen before varying Δ′. The uniqueness in test one makes each assertion independent of the supporting derivation. We use these predicates only at ordinary judgments. They depend on Δ through its conversion classes alone, when the transported judgments exist.

Q persists under reduction by definition. S persists under reduction by confluence and also backwards along reduction. In particular an S failure persists at every reduct. S implies H for the root in each actual context. Indeed Q gives H there, H is invariant under subject conversion by confluence, and marked subject reduction retains the original ordinary assignment. H by itself imposes no requirements on other positions.

### Components

Q on any constructor implies Q on each child in its formal scope. Reduce the child in place and project P at that position over every choice of the enclosing declarations. Conversely, at a product or lambda, Q on the children suffices for Q. Reductions can act only on those children, including in a saved field. A reduced domain gives precisely the same range of convertible choices. Use [the product and lambda argument for P](2026-12-15-recovery-at-every-supplied-argument.md#second-test-where-p-can-first-fail) separately in each actual context. In particular a domain with Q supplies R-valid extensions.

At an application with operator having no lambda reduct, Q on both children also suffices. There are only component reductions. Each such operator has no lambda reduct, so H at the root follows by neutral application and joining domains. Atoms have Q without additional assumptions.

It follows that at products and lambdas S is equivalent to S on all children. In one direction project the reduct witnessing Q and use the child assertions. In the other choose the children's witnesses separately and reduce under the constructor to them. For a neutral application the same equivalence holds. We only need sufficiency at such applications.

**Support at descent.** Start in a state with support and S false. At a product or lambda, if the domain fails S, choose it first. Otherwise choose a bound child failing S. The domain handles at its ordinary sort in each actual context by the root consequence of S, so at least one permitted actual extension exists. At an application descend to any child failing S if there is one. Thus strict descent on finite syntax stops at an application

    f a with S false and S true for both f and a.

The operator has a lambda reduct. No conclusion of H failure at this whole application has been made.

Keeping Δ formal avoids a quantifier exchange. If a bound field fails S, each of its reducts can face a different actual declaration making a further test fail. We did not select one declaration serving as an obstruction for all reducts.

## Third test. A substitution with no new head contraction

Suppose in a supported state that λx:L.b⟨B⟩ and c have Q, and c has an ordinary assignment convertible to L. Consider either of the following restrictions.

1. The marked c has no lambda reduct.
2. No marked reduct of b contains an application x u anywhere, even inside a stored field.

Then **Q(b[c/x])**. In particular if S fails at this contractum then c can reach a lambda, and every marked reduct of b has a further reduct containing such an application. For the latter apply the second restriction starting at any reduct of b. Both Q on the lambda and failure of S at the contractum persist.

### Proof

Every reduct of b[c/x] is a reduct b′ of b with **possibly different** reducts of c inserted at the occurrences of x. Prove this one step at a time. A step in an image changes that image only. A step from a generic redex substitutes with copies of the marked images, including in saved fields. The only remaining possibility would be a contraction of one of the images against an outside operand. This needs a lambda reduct of c and an application x u in the current open reduct. Both restrictions separately exclude it.

Fix one resulting term and one actual Γ,Δ′. We need P. Inside the inserted copies use Q(c) and [weakening of positional recovery](2026-12-15-recovery-at-every-supplied-argument.md#weakening-p-requires-a-check), since the surrounding context only extends this actual context. At the root of an inserted copy its assignment at the use is convertible to the assignment furnished by substitution. At a remaining position use the open judgment in b′, with x:L, then the intervening declarations Ξ, then w:W. P on the open reduct of the lambda gives joint recovery of this list, with all the specified sorts, over Γ,Δ′.

We claim joint recovery after homogeneous supply of c. Under restriction 1, H(c,L) gives J(c,L) because every reply is a non-lambda, so the [supply lemma](2026-12-15-recurrent-arguments-in-a-failed-typing.md#seventh-test-can-a-cut-lose-its-sort-if-all-the-images-pass-the-argument-tests) applies. Under restriction 2 a failure would expose a call in a reduct of one of Ξ,w by the [bounded call result](2026-12-15-recurrent-arguments-in-a-failed-typing.md#a-call-forced-within-a-bounded-number-of-rounds). Such a call could be lifted back into b′ by compatible marked reduction, a contradiction.

Reopen at the chosen R-valid declarations over the mixed copies. They are pointwise convertible to Ξ[c/x]. The local subject is a reduct of w[c/x] and its assignment is convertible to W[c/x]. To see the assignment comparison directly, reduce the copies separately in the marked derivation of w[c/x] after changing the local declarations by ordinary conversion. Then use uniqueness at the resulting position. Thus H from reopening suffices by conversion invariance. This covers every position and proves Q.

## Fourth test. Match the operands before the failing step

At the application in test two choose Q reducts of f and a. The application still fails S. The Q operator reaches a lambda by the neutral case. The Q argument must do so too. Otherwise contract the operator with this argument and apply test three, contradicting the persistent failure. Reduce to a lambda on each side. We now have a marked redex with Q operands and S false.

In **any chosen** actual context Γ,Δ′ of this state, and after arbitrary further marked reductions of both operands, we can reduce them further to obtain, writing plain terms in the R judgments,

    Γ,Δ′ ⊢R λx:K.z : Πx:K.E       Γ,Δ′ ⊢R d:K
    Γ,Δ′ ⊢R Πx:K.E : s             d is a lambda.

The two marked operands still satisfy Q in the formal state, K is a product, and S fails at the marked contractum z[d/x]. The choices making the R judgments may depend on Δ′.

Indeed the reduced operands retain their ordinary types up to conversion and have H in the actual context. Take an R reply for the argument at a reduct of the domain of the assigned product. Apply [matchBinder](../formal/FrontierResearch/Functions.lean#L106-L124) to the function and this reply. It supplies the further lambda reduct with **written annotation** K, an R body proof at E under x:K, the displayed product sorting and an assignment K for the reply. Introduce again. K is a product by inversion on the lambda argument. Lift both plain reductions to the chosen marked operands. Q holds at all further reducts. The failure of S persists by confluence.

There are two limits to this exact match. The R introduction need not use the saved return of the chosen marked lambda. And at this point the result is failure of S, which need not directly give a failure of H at z[d/x]. The contractum itself has an immediate R proof by exact substitution. What is forced after **every** further marked reduction of the contractum is some still further reduction with a failed H request at some position and some actual context. Such failure has genuine ordinary typing, and taking a reduct witnessing failure of H gives no R reply even after further reduction at the requested assignment.

### Repeating the argument

Return to test two at the contractum. Its failure gives the next application by finite child selection, and this construction repeats indefinitely. At every stage we may preassign any supported actual choice of the current declarations, and make the match in that context before the breaking contraction. If a new binder is retained later its declaration may be chosen as an R-sorted reduct in an extension of that **same** actual context, because its domain passes S when we choose the bound child. The old context may be kept unchanged for all later R matches. The obstructions to H used to justify S failure are still quantified over the whole family of actual contexts. We have not assumed that they occur along this chosen chain of R matches.

## Fifth test. Keep the operator body unchanged

The preceding construction can change all the code inside the operator before taking one selected step. We can arrange a different sequence with **no such changes in the body**. This time we obtain the R match on the input and written domain at every pop. We do not require an R proof of the receiving lambda at the instant of the pop.

Require S at **all current positions** of the marked term, in their formal scopes. Call this V. Thus Q implies V and V implies P. For the first implication project Q to each position. For the second use the root consequence of S at each position. V is hereditary on current subterms. It need not be preserved by a contraction. When an ambient Γ,Δ is extended by more formal declarations, a weakened Q term retains Q, and likewise S and V persist. Indeed the new actual extensions only weaken the old actual context, so the [weakening result for P](2026-12-15-recovery-at-every-supplied-argument.md#weakening-p-requires-a-check) applies, including the choices at binders inside the weakened term. Reductions under weakening come from old reductions.

A failure of V leads by strict child selections to an application f a failing S with **both children passing V**. Use the support convention of test two, descending first into any failing domain. A bound child is chosen only when the domain passes V. At a product or lambda childwise V implies V by test two. At an application with both children passing V the only remaining failure is S at the root.

Run the finite head computation of f and then the root step with a. At every intermediate point the whole application fails S by confluence, so it cannot be stuck. Stop early if the operator loses V. The first step giving such a loss does so at the local contractum, since S on each proper application ancestor **in the operator** is preserved by reduction. If no earlier step breaks V there, the final contraction gives a contractum failing S and thus V. This is the [first breaking step argument](2026-12-15-recovery-at-every-supplied-argument.md#third-test-follow-the-first-beta-step-which-breaks-p) with S in place of H. At each prospective pop, both the lambda and operand have V.

### Put the R match into the computation itself

At **each** prospective pop (λx:L.b⟨B⟩) c, use the current actual declarations. Choose an R reply d of c and a reduct K of L with

    d:K       K:p       in R
    Q(d)      Q(K)      in the formal state.

Here p is the chosen annotation sort. We can reduce past any prescribed requests on these two components. First reach Q witnesses, possible also after the requests since both components have S. H of the argument at L supplies d at some W below L. Join W with the requested Q reduct of L and ask for an R sorting at p still further, obtaining K. Reduce d's assignment to K. Lift the reductions to the marked terms. The Q assertions persist. If c has a lambda reduct, request one initially so d is a lambda and K is a product.

Change the written domain to K and the operand to d by these reductions. The marked lambda still has V. Its changed domain has Q, the formal scopes for its other two children have the same conversion classes, and S at the lambda persists. All proper application ancestors in the operator retain V if they had it, since their S persists and so does V on their children. Leave the body b and its stored return entirely unchanged until the contraction.

If V would have failed at b[c/x], V **still fails** at b[d/x]. Indeed every occurrence inside a copy of c, including its root, passes V already by weakening. Thus the failure of S is at an old position of b. Its subject after the change is a reduct of the previous one and its enclosing declarations in the body are pointwise convertible. S failure there persists. More directly, one can check for a break only on the actual matched path, as follows.

### Termination between selections

The preliminary changes to K and d may change how many subsequent head steps are needed. During one search keep the actual operator and outer operand as the current application, stopping when V fails inside the operator or when the outer contraction is taken. At each point before the outer contraction the operator has a lambda reduct, by test two. The shortest head length reaching its first lambda **cannot increase** under arbitrary compatible reductions. To check this, let a term t reach its head lambda in h steps. Take any reduct v. If h = 0 all reducts are lambdas. Otherwise t is

    (λy:M.u) r r₂ … rₖ .

While the displayed redex is retained the changes are in M,u and the operands. Its contraction gives a reduct of the original head successor by substitution and compatibility. If it was contracted in the path to v, then v itself is below that successor. These exhaust the possibilities, by the fixed outer application spine until the first head contraction. Apply induction at the original successor with bound h−1. This proves the claim, also on marked syntax.

In particular a preparation at the next head redex followed by its contraction decreases the remaining head length strictly. Changes in the outer operand do not affect the operator's head length. Thus a breaking step must be reached in finite time. At that step discard the outer stack, descend by V failure and begin again. All matches can use a single increasing chain of actual contexts chosen as in test four. This yields infinitely many breaking steps, with an R-sorted matching domain and a Q argument at **every** head contraction. Apart from the domain about to be discarded, the only preparatory reductions are in the operand about to be supplied.

## Sixth test. Each breaking step supplies a lambda

At any breaking step in test five, the actual d is a literal lambda and K a product, when one takes lambda replies whenever available. We can also locate a persistent call in the receiving code.

After the contraction b[d/x], select a failing application w[d/x] as in test five. This is an original application in b. It cannot be inside a copy of d by Q and weakening. Write Ξ for the intervening binders in b on the way to this position, in the formal context already extended by x:K. Domains of Ξ, with their specified sorts, and w, with its actual assigned type, all have S in their open scopes by V of the receiving lambda. The subject w[d/x] fails S over the intervening declarations Ξ[d/x].

**Claim.** The following two facts hold.

1. The supplied d has a lambda reduct.
2. Among the declarations of Ξ and the subject w, at least one component has this property. Every marked reduct of it has a further marked reduct with a call x u somewhere, possibly in a saved field.

To prove the first assertion suppose d has no lambda reduct. For the second suppose instead that every component can be reduced to preclude all later calls of x. In this case do so independently on each, which changes no conversion classes of declarations. In either case choose Q reducts of all components by S. They exist with all their original specified ordinary sortings or assignment by marked subject reduction. The chosen declarations are still pointwise convertible, so the Q assertions are in the required formal scopes.

Now apply the proof of test three to the chosen expression for w, including the chosen telescope in its scope **after** x. For clarity, at any remaining open position after a reduction, joint recovery before supplying d includes K, all these chosen declarations and the additional declarations leading to that position. It follows by P on K and on the separate declarations, then P from Q on the expression. The mixed-copy factorization is needed only on the expression under reduction. For the second alternative the no-call condition covers every declaration in this joint list after x, as well as the expression. Both alternatives therefore give Q on the chosen expression after supplying d, over the specialized chosen declarations. By conversion of these declarations this gives S at the failed position, a contradiction.

These are claims about calls made available in the open syntax. They do not assert that one fixed call survives, or that an actual head computation in the machine must choose any particular one. Since d was chosen to be a lambda whenever possible, the first assertion gives the promised shape. The domain K has to be a product by the R proof of d.

## Seventh test. Can preparation alone account for the infinite path?

The sequence of test five need not be a weak-head path on the original syntax. The argument and annotation may have undergone many internal steps before each contraction. In particular the code of a saved value may be much larger than at the preceding stage. Nevertheless we have the following recurrence.

> Infinitely many distinct R-matched supplies each contribute lambda nodes to **infinitely many later breaking steps**. One may choose such supplies successively so that later contributions come through all the earlier ones.

A supply here means one of the head contractions of test five, after its preparations. Its contribution refers to the **actual lambda node consumed as receiver**, not just a lambda in a discarded part of that step. Trace a surviving lambda at a reduction to its unique old node. Substitution may copy it, but creates no new lambda constructor. At a selection use the same node in the chosen child. A node passes through a supply when it occurs in the prepared operand and the traced later copy goes through the insertion of that operand into the body. Count occurrences in saved fields too.

### Proof

Start just before any stage with the current finite syntax. Trace the receiver of each future breaking step backwards to this syntax. There are only finitely many starting nodes. A node not yet passed through a supply can have at most one surviving copy **between** successive main steps. Indeed either it stays in the body or elsewhere without being copied, or it is discarded, or it enters the prepared operand. Copies made in preparing the domain disappear with the domain. Copies made in preparing the operand can contribute later only through this very supply. No other preparation is allowed. Selecting a child cannot copy a node.

Thus only finitely many future receiver deaths can occur with no passage through a supply. Also each starting node has at most one possible **first** such supply, since the operand occurrence does not survive separately when it is inserted. One first supply must therefore account for infinitely many later breaking receivers. Fix one such supply. Even a single lambda position of its prepared argument accounts for infinitely many, by finiteness.

Restart just after this supply, restricting attention to that infinite set of later receivers. The same argument now gives a later supply with infinitely many of these descendants. Iterate. The chosen sets of breaking events are nested, with each event in a set carrying the selected previous provenance. Only finitely many initial positions could be the original sources of this nested sequence. If desired fix the same original lambda position throughout by first restricting to an infinite set with that origin. The formation triple attached to the consumed lambda is then constant, regardless of the number of possible sort choices in the specification.

We may even choose the nested supplies at stages where a single incoming node has at least two copies going on to different breaking receivers. Follow a node with infinitely many such descendants. Before the first death in that infinite set it must have split into at least two copies with descendants in the set. Take the first such stage and follow one copy with infinitely many descendants, which exists by finite branching. Repeat. The copying can occur in preparing the operand or in the main substitution. In particular, a bound of one on the number of uses of the main parameter alone would not justify this last counting argument if copying in preparations were ignored.

This conclusion concerns origins. It does **not** count intact lookups of a whole saved argument after preparations. The contributing node may be deep inside it, or may have been moved out by a later contraction. Nor must a contributing supply itself be a breaking step.

## Eighth test. Return to closed normal syntax

There is an equivalent test for universal historical EP in Ω⁺, and separately for EP in ★. Use the distinguished sort e in each case. An N proof uses just the common rules with all subjects, assignments and declarations normal, as in [the normal derivation argument](2026-12-15-identity-self-loop.md#exact-normal-derivations). Use the marks and saved fields of these exact proofs.

Take any telescope Z with N declaration sortings in order, and an N proof Z ⊢ E:e. The actuals qⱼ are closed normal projections, one for each parameter. They have the form

    Zⱼ = the part of Z strictly before j
    Zⱼ ⊢ Xⱼ:e       by N
    Cⱼ = ΠZⱼ.Xⱼ
    qⱼ = λF:Cⱼ.F q₁ … qⱼ₋₁ .

Use every preceding actual in order, including the empty list at the first parameter. Require an R assignment for each qⱼ convertible to its declaration specialized at its predecessors, as in [C089](../research/claims/C089.md#tests). The assignment need not be normal. Require in addition a marked ordinary derivation of qⱼ at such an assignment, with Q in the empty context. The R and marked assignments can differ by conversion. One can restrict the declarations to Cⱼ → Yⱼ with Yⱼ of N sort e in Zⱼ and with Xⱼ,Yⱼ convertible **after** earlier supplies.

**Equivalent assertion.** Every marked E(q) from these data satisfies S in the empty context. Here and below the marks on the actuals come from the indicated derivations. The assertion quantifies over choices meeting the hypotheses. The proof does not infer S from existence of an R proof at a single reduct.

First, EP implies Q at any ordinarily supported marked term in any state. At each position of any reduct in any allowed actual context, use ordinary transport and subject reduction. Apply EP after any requested reduction of the plain subject, then drop the last expansion if present, obtaining H. This proves necessity.

Conversely suppose the asserted test holds. An N proof over an N telescope gives Q with its indicated marks. The marked syntax has no redex even inside saved returns. In any R-valid context with convertible declarations the variables have the originally required types by reduction to normal form. Use exact R substitution on the N proofs at each position. This also works after extending the open scope under the binders of the proof.

We can now use [the representation argument of C088](../research/claims/C088.md#3-normal-representatives-of-ordinary-judgments) with the following invariant, starting from the empty older telescope. Keep exact normal generic proofs, the projection form above, the R supply and Q on all the marked actuals. The only extra issue is the [change of type](../research/claims/C088.md#2-a-change-of-type-in-normal-syntax). We give the check since the call to the asserted test must be on the **earlier** telescope.

With normal generic local suffix Δ′ of arbitrary length and old actuals q, take m′:U, U:s, V:t by N in Z,Δ′, with U(q) ≡ V(q). Set

    X = ΠΔ′.Π_:e.U       Y = ΠΔ′.Π_:e.V       C = ΠZ.X .

These have N sort e in the indicated scopes, by the mixed product rules. Apply the assertion on Z to the N proof of X:e, giving S for X(q). Choose a Q reduct, then by H at the root an R-sorted further reduct W:e. Lift this last reduction to the Q reduct. Thus W itself has Q with that marking. In particular no closed-specialization assumption is used at an arbitrary unmarked telescope.

Add c:C → Y at the end of Z and supply the projection r = λF:C.F q. R types F q at X(q) by joining just the current domains with the argument assignments as in [C088 §1](../research/claims/C088.md#1-a-normal-call). Reduce the assignment to W and introduce r at C → W. This is convertible to the required type. For the marks take the N proof for C, the neutral spine with the given marked actuals, and W as the saved assignment. The ordinary spine has return X(q), convertible to the sorted W. The spine satisfies Q in the formal context F:C by repeated neutral application, since the old marked actuals have Q under weakening. W has Q there as well. Therefore the marked projection has Q by test two. Its plain form is normal, whether or not W is.

The new neutral term is

    c (λZ.λΔ′.λ_:e.m′) Δ′ e .

It has N type V and specializes by reduction to m′(q) up to naming. The displayed abstraction uses fresh copies of the binders. Applying to the local variables preserves normality of the assigned type, as does the last unused input. In the rest of the enriched derivation induction use [the exact normal construction at each rule](2026-12-15-identity-self-loop.md#why-the-weaker-premise-suffices-at-every-cast). In particular at an application first give **both** operands neutral representatives at the represented product and domain. Substitution of the neutral argument in the represented codomain proof preserves N throughout. At conversion represent the target sorting and use the change above. At binders use represented declarations with their exact sortings. Weakening places later cast parameters before the local suffix and keeps all previous generic proofs. This establishes the same representation for closed ordinary judgments, preserving literal sort assignments, with the additional invariant on the actuals.

On failure of EP take a closed ordinary judgment M:e with no R-sorted reduct from [C092](../research/claims/C092.md#the-more-restrictive-test), using the later development if necessary. Its representation has E(q) ↠ M. Apply the assertion at the end for S, hence H at e. Request the reduction to M. This contradicts the loss. The argument takes the full suffix from C092 with any prescribed length bound. It does not impose that same bound on the number of projection parameters produced by the representation.

### A consequence at the last projection

On failure choose data violating the assertion with the **least number** of projection parameters among the restricted data with declarations Cⱼ → Yⱼ. There is at least one, by the N argument at the empty list. Write q for all but the last actual, Z for their telescope, x:C → Y for the last declaration, r = λF:C.F q for its actual, and E for the original final expression. We have

    S((Πx:C → Y.E)(q))       but       ¬ S(E(q,r)) .

Indeed the first product has N sort e before supply, with the given markings and the rule (e,e,e). Use minimality. Project S to get S of the specialized domain and S of the body under the corresponding formal binder. The latter is an assertion over all convertible R-valid choices at x. The actual r already has Q. Thus a **single** projection breaks the passage from these generic S assertions to the specialized one. One may choose Q reducts of both generic fields first. The failure after supplying r persists under those reductions. This isolates an unproved step even when the earlier dependent declarations have been treated uniformly.

There is also a closed two-operand formulation of these failing data. Restore the full Z,q including the last parameter and set

    L = ΠZ.e       f = λz:L.z q       a = λZ.E .

The two operands are normal with exact R types L → e and L. Both have Q. For a use its N proof. For f use the neutral argument proof above with constant return e. The marked application f a fails S since it reduces to E(q) with the given markings. This strengthens the starting conditions on the operands for the S problem. It does not show that this particular f a fails H.

## Status

The arguments are ordinary proofs except for the narrow check below. Independent review covered the context quantifiers, marked reductions, choice of R matches, recurrence and the projection equivalence. The minimality argument uses the restricted declaration form explicitly. [C018](../research/claims/C018.md) can produce repeated descents by unfolding a saved return at an identity which already has an R proof. The antecedent here is a persistent failure of positional recovery, which is not certified by choosing some infinite unfolding. The paired binders do not require a different mark comparison or a particular product display. Neither argument refutes nor proves historical EP. The [printed rule](../research/claims/C001.md) is separately refuted.

**Open question.** In the last-projection test, does substituting the projection into the remaining Q field always yield S? When an argument F receives the earlier actuals, minimality covers their use in exact normal generic proofs. The actual F may already have been computed with other copies of the projection.

## Head length check

The following Lean 4.33.1 stdin check at 35d8390 verifies the plain head-length inequality of test five directly against the repository definitions of Step and Red. The reported axioms are propext and Quot.sound. Erasure maps each marked head step to a plain one and head steps lift with the same count, since no inspection of saved returns is required. The code does not formalize the other arguments.

<details>
<summary>Weak-head steps to a lambda after compatible reduction</summary>

```lean
import FrontierResearch.WeakHead
import FrontierResearch.Root
namespace FrontierResearch.HeadLength
open Tm WeakHead
universe u
variable {S : Type u} {t v w : Tm S} {n : Nat}

theorem project (h : Step t w) (r : Red t v) :
    Red w v ∨ ∃ z, Step v z ∧ Red w z := by
  induction h generalizing v with
  | @root A b a =>
    obtain ⟨g,c,p,q,s⟩ := Root.fromApp r
    obtain ⟨X,d,rfl,_,k⟩ := Root.fromLam p
    have y : Red (b.inst a) (d.inst c) :=
      (k.sub (single a)).trans (Root.arg d q)
    rcases s with rfl | ⟨_,_,e,l⟩
    · exact .inr ⟨_,.root,y⟩
    · cases e
      exact .inl (y.trans l)
  | left _ ih =>
    obtain ⟨g,c,p,q,s⟩ := Root.fromApp r
    rcases ih p with u | ⟨z,j,m⟩
    · left
      rcases s with rfl | ⟨_,_,rfl,l⟩
      · exact .app u q
      · exact (Red.app u q).trans (Red.beta.trans l)
    · rcases s with rfl | ⟨_,_,rfl,_⟩
      · exact .inr ⟨_,.left j,.app m q⟩
      · cases j

inductive Length : Tm S → Nat → Prop
  | done {X b} : Length (.lam X b) 0
  | next {f g k} : Step f g → Length g k → Length f (k+1)

theorem shorter (h : Length t n) (r : Red t v) :
    ∃ k, k ≤ n ∧ Length v k := by
  induction h generalizing v with
  | done =>
    obtain ⟨_,_,rfl,_,_⟩ := Root.fromLam r
    exact ⟨0,Nat.le_refl _,.done⟩
  | next s _ ih =>
    rcases project s r with p | ⟨z,q,p⟩
    · obtain ⟨k,l,h⟩ := ih p
      exact ⟨k,Nat.le.step l,h⟩
    · obtain ⟨k,l,h⟩ := ih p
      exact ⟨k+1,Nat.succ_le_succ l,.next q h⟩
#print axioms shorter
end FrontierResearch.HeadLength
```

</details>
