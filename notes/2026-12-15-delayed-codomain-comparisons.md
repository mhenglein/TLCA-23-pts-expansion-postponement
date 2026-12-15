# Passing both annotations through a delayed codomain

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7721991854) · [Problem](../research/problem.md)

**Results.** [A forced product](#first-test-a-common-reduct-can-be-forced-to-start-with-a-product) can give strict descent even with two applications as the inputs to conversion. [An exact deletion test](#seventh-test-follow-the-surviving-step-and-its-other-annotation) characterizes terms convertible to successful displays by a uniform bound on certain internal steps, tracking both annotations. The bound [survives fresh starts](#eighth-test-restarting-the-bound-and-locating-the-unbounded-steps). No ordinary witness or universal exclusion is known.

## Plan before investigation

Take P as in the [head test](2026-12-14-head-provenance.md). An ordinarily sorted term has to reach a product by deterministic weak-head computation, then show one of the following codomains **without further contraction**.

    Πk:Z.k (λh:X.h a)        Πk:Z.k (λh:X.(I(Y) h) a)
    I(Y) = λz:Y.z .

Continue at X in both cases, and also at Y in the second. Require success at every finite address. An ordinary typing with P would refute historical EP. [Paired binders](2026-12-14-head-test-limit.md) preclude assuming this form in every failure. Finite escape alone would leave [dependent transport](2026-12-15-actual-applications.md#outcome-and-next-question) open.

At an active supply the demand on an identity requires a type convertible to its annotation but already exposing a product. The result field may have computation left to do before exposing another display. Try to follow the common reduct as in [C038](../research/claims/C038.md), now taking both children into account. Check the [delayed construction](2026-12-15-first-bad-subterm.md#second-test-a-finite-display-at-each-depth-does-not-suffice) and whether the next comparison can avoid either input already being a product. Try to rule out or construct a recurrent typed example. Stop within eight unsuccessful tests.

## First test. A common reduct can be forced to start with a product

Call U forced if **every reduct of U having P is literally a product**. Call U exposed if it has a reduct with P, as in H of the [first-subterm argument](2026-12-15-first-bad-subterm.md#first-test-what-the-assigned-types-must-contain). All tests are on raw syntax except where typing is specified. Write ↠ for compatible reduction, ⇝ for zero or more deterministic weak-head steps, and ≡ for conversion. Recall P is preserved by reduction. Indeed the first head product of a reduct is a reduct of the first product, by head factorization applied at that endpoint. The displayed shape survives, with a possible change from wrapped to direct. The remaining children are reducts of the old children. Induct on finite depth.

If V has P and U ≡ V then every common reduct has P. In particular it is a product if U is forced, even if **neither input** is a product. This replaces the literal-product premise in one use of C038. Forcedness alone is vacuous without exposure. Here is a sufficient test decided from finite syntax.

    U = (λf:A.Πr:L.f b₁ … bₖ) d      with k > 0 .

A reduct which has not contracted the outer redex keeps the neutral spine in the open body. Its first head product has an application in the codomain irrespective of any internal work on d. Hence it cannot have P. A reduct contracting the outer redex has a permanent product head. This argument allows arbitrary dependence on r in the arguments of f and arbitrary annotations. More generally a lambda body which is a product suffices when every reduct of its open codomain is an application. Here one must exclude a bare substitution variable in place of the application.

## Second test. A delayed frame inherits a smaller witness

For U use the following observation, allowing work *below* its product in this test.

    U ⇝ Πr:A.B              B ⇝ Πk:Z.k (λh:X.b) .

No condition on b is needed for the first implication. Suppose U is forced and exposed. Choose any Q with U ↠ Q and P(Q). Then Q is a product with the required display. Its written receiver annotation X′ is a reduct of X, and P(X′) holds. Indeed the first factorization gives the two field reductions to Q. The second gives the reductions inside the displayed codomain of Q. The neutral head k, the argument lambda and its annotation position persist, so X ↠ X′. By scope we count both terms under the same two binders.

It follows that **no term at the start of an infinite succession of these observations through X at forced nodes is exposed**. Otherwise carry Q to the actual subterm X′, strictly smaller, and repeat. There are no uniform bounds on the delays, context lengths or sizes of the observed U, B or X. This excludes comparison to *any* successful term, in particular at a demanded identity type. Weakening of a successor or reindexing variables by a renaming with a left inverse can be undone by the inverse on the reductions. For P use stability under raw substitution. Renaming does not change the strict size inequality.

If b = (I(Y) h) a and the wrapper is retained in Q, the same inheritance holds simultaneously for Y. If the wrapper has contracted, Q gives the receiver but no literal subterm for the other branch. In ordinary typing X and Y are convertible by generation. This gives exposure for Y by confluence, without the same size bound. Using the latter bound at an erased wrapper would require a further proof.

## Third test. A typed recurring delay at nonproduct nodes

Use ★ and the [C018 open seed](../research/claims/C018.md#a-loop-with-a-visible-identity). For t:★ write

    A = (★ → ★) → ★
    D = λf:(★ → ★).Πr:★.f ★
    b(t) = λw:★.t                 V(t) = D b(t)
    L(z,t) = z b(t)              H(z,t) = L(z,t) → (★ → t)
    K(z,t) = (L(z,t) → t) → ★
    R(z,t,v) = Πk:K(z,t).k (λh:L(z,t).(v h) ★)
    G = λt:★.(λz:A.λv:H(z,t).R(z,t,v)) D I(V(t)) .

The open R in this display is a term abbreviation. Under z:A, v:H(z,t), the body (v h) ★ has assignment t. Thus k accepts the displayed lambda at the exact type L(z,t) → t. All the written domains have sort ★. The first supplied value D has type A. Since V(t) ↠ ★ → t, I(V(t)) has a type convertible to H(D,t). The call even works with assignment reductions alone. Its domain H(D,t) is reached by reducing only the result in V(t) → V(t). The call returns ★. Thus G:★ → ★.

Use G for the C018 operator. With Tᵢ the unnormalized stages there, put Vᵢ = V(Tᵢ). The initial T₀ has R sort ★ by the open seed and exact substitution. Hence V₀ also has that sort. The [two head computations](../research/claims/C018.md#a-loop-with-a-visible-identity) followed by three steps at G and its arguments give

    Vᵢ ⇝ Πr:★.b(Tᵢ) ★
    b(Tᵢ) ★ ⇝ Tᵢ ⇝ G Tᵢ₊₁ ⇝ R(D,Tᵢ₊₁,I(Vᵢ₊₁)) .

At each observation the two written annotations are Vᵢ₊₁, and **none** of these terms Vᵢ is a literal product. Vᵢ is forced by the first test. Thus no Vᵢ is convertible to a term with P. At the display, however, the value D has already been supplied. Keeping z open would block even ordinary acceptance of the identity, since z b(t) cannot convert to ★ → t. The mismatch and later agreement genuinely recur. This control still has a shortcut by preprocessing the closed delay operator inside the program. The proof through forcedness makes no preprocessing assumption.

## Fourth test. Can forcing always be arranged at a chosen child?

Given any ready X with first product Πr:A.B, it is easy to obtain a forced **convertible** term in raw syntax, for instance

    (λf:L.Πr:A.f r) (λr:A.B)

for an arbitrary annotation L, with the appropriate weakenings. In ★ with an ordinarily sorted product take L = A → ★ for ordinary typing. This construction alone does not iterate the second test. The annotation inherited there has to be reached by reduction from the next term in the chain. Replacing X by a convertible term can require a new join, with no size decrease.

A useful variant permits following the identity even after it disappears. At each observation choose Y in a wrapped display if Y ↠ X in the actual scope, with X weakened under h. A reduct with the wrapper gives the subterm for Y directly. In the erased case weaken X′ under h and compose Y ↠ X ↠ X′. This still strictly decreases size. One may also follow an arbitrary earlier expression reducing to the chosen child. In all these cases the **new** current term must be forced to make the next selection. This observation uses no matching up to expansion.

The size problem with mere conversion already arises in ordinary typing with a fixed receiver and a fixed contractum.

## Fifth test. Erasure can cost an arbitrarily large join

In ★ take a fixed ordinarily sorted X with first product Πr:D.E. In the extension a:D write B = E[a/r] and

    Q(Y) = Πw:★.Πk:((X → B) → ★).k (λh:X.(I(Y) h) a) .

For any reduct Y of X the annotation Y has sort ★ and converts to X. The body of the displayed lambda has type B. Thus Q(Y) has ordinary sort ★, and one contraction gives the same direct display Q₀ for all Y.

For an unconditional example use the [C018 operator](../research/claims/C018.md#a-loop-with-a-visible-identity) λt:★.Πv:t.★ giving Tᵢ ⇝ Πv:Tᵢ₊₁.★. Put

    M = ★ → T₀
    X = ★ → Πj:((M → T₀) → ★).j (λz:M.z ★) .

This has sort ★. Produce Yₙ from X by unfolding the T₀ in the written annotation M of z to depth n in its domain fields. All these products persist in every reduct of Yₙ. Thus every common reduct with X has at least n product nodes, even though Q₀ and its receiver X are fixed. The example has two successive immediate displays, at Q₀ and X. It says nothing about infinite success.

In fact if any ordinarily sorted term with P exists, use it for X in ★ after erasing sort names. Take Yₙ by exposing n successive products along its receiver path, reducing each receiver annotation in place. All n products persist. Indeed the surrounding k with its argument lambda retains the annotation position, and contraction of an identity inside the lambda does not affect that position. Thus Q(Yₙ) and Q₀ have P, every Yₙ is forced for n positive, and **no bound depending only on Q₀** could cover the new common reduct. This is conditional, with no proposed infinite term. A uniform use of such a bound for this class would already exclude the desired witness.

## Sixth test. Which steps must disappear simultaneously?

The product-forcing test still needs a forced term at each selection. A different obstruction tracks the exact residual steps **before** making any commitments to common reducts. It applies also when the observations have arbitrary computations under the inner binder and inside the lambda.

Use a deterministic experiment on a term T. Each line runs only the weak-head steps needed to reach its indicated endpoint, with the indicated exact number of arguments at variable heads.

    (0)  T ⇝ Πr:A.B
    (1)  B ⇝ Πk:Z.C
    (2)  C ⇝ k L
    (3)  L ⇝ λh:X.N
    (4)  N ⇝ h a

Keep the exact X from line 3 for the next iteration. The computation in line 4 does not change X. A wrong head, wrong arity or divergence fails that observation. Each successful finite prefix gives an ordered list of head contractions, separated by the indicated inspections. Keep the binders in scope. Only line 0 works on the whole receiver rather than its displayed fields.

For a successful infinite experiment give each head contraction a positive integer as follows.

1. Mark every redex in the initial term. In a head contraction copy or discard the marks in the body and argument by the same substitution, including under binders. The contracted application disappears. An application which **becomes** a redex does not thereby receive a mark. At the inspections take the indicated subterms, with their marks.
2. Give value 1 to each contraction of a marked redex. Delete those steps from the list. The remaining steps, with the same inspections, are exactly the experiment on the complete development of T. Repeat from that term, marking its redexes afresh, and give value 2 to the steps deleted this time. Continue in order. Refer to the value of a step as its round.

Here and throughout, complete development includes binder annotations. We justify that the algorithm is well defined on any successful finite prefix ending at an inspection. At a marked term develop just its marked applications recursively, developing their pieces before contracting the root. This operation commutes with substitution carrying the marks, by structural induction. In particular an application not marked before substitution is still interpreted by juxtaposition, even if its new head is a lambda.

Consider one head contraction with its trailing stack. No enclosing application on the stack is marked, since its left side is an application. If the contracted application is marked, development of the marked state gives identical answers before and after the step by substitution. Otherwise development carries the step to exactly one head contraction on the developed side, with the developed trailing stack. At each inspection the outer product, lambda or neutral spine persists through development, and development of each selected part gives the selected part of the developed state. This proves the deletion assertion by determinism, including the transition from 4 to the stored annotation. It is independent of the length of the prefix. Further, the very first remaining step in a prefix is marked at the start of the next pass, since the preceding inspections alone create no redex. Each step therefore has finite round, bounded by its position among contractions counted from 1. Computing a round requires only finite prefixes. It need not be bounded uniformly over the infinite experiment.

**Necessary separation.** Suppose some reduct of T has P. Then the experiment succeeds forever. There is a **single bound** on the rounds of all steps in lines 1–3 and all but at most one step in each line 4. If T is ordinarily typed, the maxima of rounds in the respective lines 4 (use zero if empty) are **unbounded**, even after dropping any finite initial segment of the experiment.

Indeed each indicated inspection terminates in T itself by weak-head standardization at the head of a reduct with P. Here one uses standardization also for lambdas and neutral spines, or the ordinary head factorization at those constructors. Explicitly a product with P gives a displayed product in the codomain and a neutral k with one lambda argument there. Inside the lambda the body reduces to h with one argument. Factor the path to these observations successively. The annotation of the observed lambda reduces to a term with P by projection. This restarts the argument under the two binders. For the bound take a complete development iterate Tᵇ below the given successful reduct, by [cofinality](../research/claims/C007.md). It too has P. Thus in the experiment there, lines 1–3 have no steps and line 4 has either no steps or exactly the one contraction (I(Y) h) a → h a. By deletion and preservation of order the bound b works as stated.

If also these maxima were bounded, some Tᵈ would have all steps confined to line 0 forever. By ordinary subject reduction it would be typed. This contradicts [C040](../research/claims/C040.md), since the exact argument lambda at each first product would already contain the direct call h a. Finitely many extra steps cannot account for unboundedness since each has finite round. In particular, an infinite experiment with unbounded rounds in lines 1–3 or unbounded second largest rounds in line 4 cannot come from any term convertible to a successful one. Count multiplicity when taking the second largest round.

**Correction to a tempting inference.** The one possible exception in line 4 need not be its last step. For an ordinary finite control put D = ★ → ★, and use

    R(u) = Πr:★.Πk:((D → ★) → ★).k (λh:D.(u h) ★)
    W = λz:D.I(D) z .

Take λu:(D → D).R(u), put n unused ★ binders before it, and apply to n copies of ★ followed by W. These terms have ordinary sort ★ by the displayed assignments. In line 4 the steps are

    (W h) ★ → (I(D) h) ★ → h ★ .

The last step has round 1, since the occurrence in W is marked initially. The first step has round n+2. Indeed each pass removes only the next initial head application in the sequence of n+1 binders, with W internally developed on the first pass. The application u h was not a redex until the last binder was supplied. In particular choosing the last step cannot give a general bound even on these first observations.

## Seventh test. Follow the surviving step and its other annotation

There is an exact test on the original computation with **one uniform bound b**. It does not require guessing how the two paths through each active supply are related. Use the finite-prefix deletion procedure in the sixth test. Allow the current path to fork at a step that survives all b passes. Keep the original marks on every component on both continuing paths in a pass. In particular do **not** start over by marking a newly selected component. In the next pass start from the developed initial term as before. Operationally every question about deletion here uses the trace of a finite path from the root, with its previously chosen inspections. No marks from one unrelated continuation are used in another.

At each visit perform lines 0–4. Require all five endpoints. Continue at X as before. Require every step in lines 1–3 to be deleted within b passes. In line 4 require either no surviving step or exactly one. For a survivor inspect the head redex **before** doing that step in the original calculation. Write this state

    (λz:Y.p) q a₁ … aₘ .

Require m = 1. Make two additional head inspections p ⇝ z and q ⇝ h, with no arguments at either endpoint. Require that every step of these two computations be deleted within the same b passes. Finally start another full visit at Y from this same state, with the inherited computation history. The variable z remains free only in the inspection of p. All conditions apply at every finite address. The bound can be zero.

**Claim.** These conditions hold for b precisely when the b-th complete development of the initial term has P. Thus exposure is equivalent to existence of such a bound.

For a surviving step, the one-pass simulation in the sixth test relates the states immediately before that step by development of their marked pieces. In particular the redex stays a redex, its parameter is still z and its trailing stack has the same length. We can branch to p, q and Y with their inherited marks. This assertion can be iterated as long as the step survives. In a projection to p or q, having exactly the stated bare variable after b passes is equivalent to the head inspection of that piece succeeding with no step left after b passes. For necessity use factorization at the variable first. In a projection to Y the same simulation is available at every new line.

Consequently, if the requirements hold, the b-th experiment has the literal product codomain, the literal lambda argument and either h a or the sole step (I(Y′) h) a → h a. Here Y′ is exactly the result of passing the inspected Y through the b projections. Its continuation is included just when needed. The receiver continuation is always included. Induct on finite address length to get P. Conversely if the b-th development has P, head factorization and the deletion procedure give the original inspections and the required bounds. The surviving contraction, when present, has exactly the indicated pieces in the b-th experiment, so the branch to its annotation has P. Induct again on finite depth. This argument also works for raw terms.

There is a distinction between inherited and fresh marks. One cannot keep following a Y in later projections from the root after the step supplying that Y has disappeared. There is a way to restart at a selected node without increasing the bound.

## Eighth test. Restarting the bound and locating the unbounded steps

Take any node U visited in the original two-branch experiment for a successful bound b. Then **the b-th complete development of U itself has P**. In particular one bound suffices for fresh starts at arbitrarily deep nodes visited by this experiment. This assertion need not identify the nodes visited in the two runs after the restart.

Indeed the projections with inherited marks carry U to a successful term in b parallel steps. Each development with just the inherited marks is a parallel step by structural induction. By the [triangle](../research/claims/C006.md) and [monotonicity](../research/claims/C007.md) laws this successful term reduces to the b-th complete development of U. For one step this is the triangle. If R ⇒ S and S reaches the endpoint in j parallel steps, the endpoint reduces to the j-th development of S by induction. Since S ⇒ R⁺, monotonicity carries that development to the (j+1)-st development of R. Apply persistence of P. This works for b = 0 too.

There is also a restriction on **where** the large rounds must occur. At any such fresh start take only receiver continuations in the original experiment. Some steps of line 0 must have arbitrarily large rounds. Otherwise, if all these steps are gone by pass d, then in the d-th term every receiver is already a product at entry. Increase d to at least b, so all displays are immediate outside the possible identity step. From a product proceed through its codomain, the argument of k and the lambda annotation, a strict subterm. The inspection in line 4 cannot change that annotation. This yields an infinite strict descent in a finite term. This part uses no typing.

Moreover a line 0 step of round larger than b cannot occur at a forced node. Indeed the b-th projection of the term at that node has P and is a reduct of the original node. If forced it must already be a product. Thus unbounded computation is necessary specifically at **nonforced** nodes, even if forced and nonforced nodes alternate. For ordinary inputs the sixth test moreover gives unbounded exceptional rounds in line 4 on every freshly restarted receiver path. Its ordinary typing follows by generation and subject reduction along the original inspections, also when entering the annotation Y of a surviving contraction. In particular the two requirements on large rounds hold on the receiver continuation from each side of every retained fork, always counting fresh rounds relative to that side.

The Vᵢ in the third test actually have unbounded rounds in line 1. Otherwise after some number of passes line 1 has no steps anywhere, and lines 2 and 3 were already immediate at every node. The projected term at each entry is a reduct of Vᵢ. Every such reduct with an immediate product codomain after line 0 is already a product by the first test's calculation, without any assumption on the body of the lambda. Thus every line 0 is empty on this projection as well, giving the same infinite subterm descent. This detects the obstruction directly in the delays. It does not require computing any round by search.

**Ordered predecessors.** Independent review gives a stronger conclusion. For a line 4 survivor of round r > b+1 on a receiver path there are earlier line 0 steps of rounds

    b+1, b+2, …, r−1

in strictly increasing order of occurrence. Indeed keep the prefix ending at the survivor and omit the earlier line 4 inspections, since the stored receivers do not depend on them. None of those omitted steps affects marks in the prefix retained. After b passes all the remaining steps preceding this survivor are in line 0. In each subsequent pass the first remaining step of the prefix is marked. Until pass r this first step must therefore be earlier than the survivor. This proves the claim and shows that line 0 realizes **every** round above b on the receiver path of an ordinarily typed success. For a path starting below a previous Y choice, use this conclusion with rounds freshly counted from that annotation, as justified above. It needs no projection through an erased selection.

The inspection of q in the seventh test is redundant. With a single surviving step, one trailing argument and the projected p equal to z, the step has result q′ a′ for the projected terms. This is literally h applied to one argument since the projected terminal head and arity persist. Hence q′ = h.

## Outcome

**Open.** The proofs are informal. Independent review checked the controls, forced descent, deletion, branching and restart and suggested the final refinements. The negative control has arbitrarily deep observations, yet its delay in line 1 cannot be cleared by any fixed number of passes. The issue is whether an ordinary derivation can realize unbounded rounds in the supplying computation and the final identity while keeping every other internal delay bounded on both branches. This requires relating the rounds of actual head computations to the type comparisons at the supply. The argument above uses typing only for part of that task. The [full transport problem](2026-12-15-actual-applications.md#outcome-and-next-question) remains even if this special witness is excluded. The printed direction stays separately refuted.
