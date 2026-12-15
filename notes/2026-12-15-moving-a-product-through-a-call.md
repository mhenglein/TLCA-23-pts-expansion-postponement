# Moving a product through a call

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7726922585) · [Problem](../research/problem.md)

**Results.** An unconditional domain comparison [recovers a declaration](#fifth-test-the-delayed-paired-loop-no-longer-obstructs-naming) missed by exact names, given Six. The dependent return admits a [one-way transfer](#seventh-test-both-parts-of-the-call-can-depend-on-the-binder) under a comparison hypothesis on its domain. Removing that hypothesis in general is [equivalent to historical EP](#eighth-test-removing-the-hypothesis-would-solve-ep). Both EP and Six remain open.

## Plan before investigation

A [closed R-sorted type](2026-12-15-normal-names-for-declarations.md#eighth-test-independence-alone-does-not-suffice) defeats the exact bounds in the previous telescope argument. In that example the difficulty is in the domain. Can we transport a typing by moving the product out of a call in the domain, while still recovering the original typing? Use the [C112 comparison](../research/claims/C112.md#the-comparison), check both directions and arbitrary instances of the calls, including those under binders and in later arguments. Try the analogous question for the **return**, where [C068](../research/claims/C068.md) and [C096](../research/claims/C096.md) test historical EP. Compare the [paired binders](2026-12-14-head-test-limit.md). Pivot within eight unsuccessful tests.

## First test. A product can change its domain

Use any PTS for this test. Write T ⪯ U in Γ for [Fits](../formal/FrontierResearch/ResidualCallChallenge.lean) at these expressions. The two expressions must be convertible. A challenge can make an ordinary simultaneous substitution on both sides, or reduce the left alone. When T has R sort s, one must be able to choose a reduct V of U with R sort s and continue at T,V. When T = Πx:A.B and a has some ordinary type convertible to A, one must be able to choose U ↠ Πx:X.Y and continue at B[a/x],Y[a/x]. The greatest relation satisfying all these conditions is used, so it suffices to exhibit such a relation. We can include already established comparisons. The relation is transitive and includes T ⪯ U if U ↠ T.

**Domain rule.** For any expression B in the extended syntax,

    A ⪯ X     implies     Πx:A.B ⪯ Πx:X.B .

The comparison has the **same direction**. The rule concerns recovery of assignments. In particular no initial sorts of the two domains are needed.

Use all pairs Πx:A.B, Πx:X.C with A ⪯ X and C ↠ B, together with ⪯. Conversion, substitution and left reduction follow immediately, using lifting of substitutions and componentwise reduction at products. At an application choose the right product itself. C[a/x] ↠ B[a/x] gives the comparison.

At a sorting demand invert the formation of the left product. Take A:p and B:q under x:A by R with their actual rule. Choose X ↠ X′ with X′:p by R and A ⪯ X′. Under x:X′ the new variable is an answer to the old declaration. Indeed the comparison weakens and the new assignment is given by lookup. Older variables are unchanged. Apply the [C112 substitution lemma](../formal/FrontierResearch/ResidualCallSupply.lean) to B:q. An answer at a sort yields exactly that sort by assignment reduction. Thus B:q under x:X′. Form Πx:X′.B by the same rule. This is a reduct of the right product and the comparison continues in the displayed family. This proves the rule.

Combining with [codomain transport](../formal/FrontierResearch/ResidualCallCod.lean), if A has an ordinary sort, A ⪯ X and B ⪯ Y under x:A, then Πx:A.B ⪯ Πx:X.Y. First change just B, then just A. The intermediate product uses the old domain. These facts apply repeatedly to an arbitrary telescope.

### Use for naming a variable

Suppose Γ is R-valid and x:X has to be added. If A ⪯ X and both declarations are R-sorted, every R proof over x:A transfers to one over x:X with a related assignment, using that same variable for x. For a sorted R assignment T of a subject, transport both judgments. The sorting gives T:s in the new context. The body typing gives a new assignment U with T ⪯ U. Request the sort s, take the resulting reduct as body assignment, and use its R sorting. In particular the **existence of a sorted assignment** survives. This calculation needs no reduction of X to A.

Any additional R-valid telescope over x:A with unchanged syntax can be transferred in order by the same argument at the literal declaration sorts. For longer changes take each comparison at the appropriate changed prefix. We will use this with a previously unrepresentable declaration X and an A to which the [normal names theorem](2026-12-15-normal-names-for-declarations.md#sixth-test-an-arbitrary-sequence-of-product-exposures) applies.

## Second test. Form a product inside a computation

Use [Fresh](../research/claims/C099.md) at e, as in ★ and Ω⁺. In particular e:e and both mixed rules hold. By C099, if a term has a D assignment ending in e after a chain of products, every D assignment of that term is convertible to it. This includes the empty chain. Hence if Γ ⊢D t:e, **any** R typing of t gives Γ ⊢R t:e by reduction to the literal sort. Any actual R sort of t is e.

Fix an ordinarily sorted C in the ambient context. Consider either choice

    P(N) = N → C          or          P(N) = C → N .

Both are nondependent arrows. We allow C to be open and respond to ambient substitution. For N of ordinary sort e these have ordinary sort e. Build pairs N,M as follows. Both terms have ordinary sort e. M forms P inside the computation of N. Use the **same** C throughout the following construction, weakened under any new binders.

* At a leaf take N = b and M = P(b), where b:e by D. No restriction on b.
* Given a pair B,B′ in Γ,y:A, use

      N = (λy:A.B) d           M = (λy:A.B′) d

  for any ordinarily sorted A with d:A by D.
* With the same pair and domain, also allow

      N = p (λy:A.B)           M = p (λy:A.B′)

  where p has D type (Πy:A.e) → e. Require p to reach a lambda and every lambda reduct of p to have form λk:K.k d with k absent from d. Require the same under each ordinary substitution of the ambient context. The operand d and the annotation K can vary with the reduct. This condition remains true at each reduct of p by confluence. No requirement on arguments supplied to y at other occurrences is imposed.

For example the last clause allows a lambda block ending in λk:K.k d with k absent from d, applied to exactly the arguments preceding k. The condition also holds under raw substitutions. A lambda at the root can arise only by consuming those applications. Internal reductions under the surviving k retain its application and keep the operand independent of k. In particular p can still have a long computation to its first lambda. The sole assumption on p besides ordinary typing and reachability concerns which literal lambdas can appear.

**Three facts about the construction.**

1. It is preserved by ordinary substitution and ordinary change of declarations. It is also preserved by changing just the designated C to any reduct, with that change made at the leaf of M.
2. Any reduction of N can be matched by reducing M so that the pair still holds with C unchanged. Any reduction of M can be matched by reducing N so that the pair still holds with some corresponding reduct of C. We allow zero steps.
3. There exists a reduction M ↠ P(L) with N ↠ L and C unchanged. In particular M ≡ P(N).

For 1, lift the ordinary map over each frame and use substitution at the leaf. A change of declaration uses an ordinary identity map. The final condition on p transfers by composition. For 2, match one step. At the leaf match the step on b within P(b), or just reduce C on that side. In either application clause mirror a step in the identical parts. When A changes use ordinary context change in the body and conversion at the operand or the type of p. In the bodies use the induction hypothesis. A root step of the first application substitutes d in the pair under y. For a root step of the last application p is literally λk:K.k d. Both contractions give the preceding application clause with the very same d. Its D assignment at A follows by generation and conversion in the ordinary reduct (λy:A.B) d. There is no need for an R typing of d. This lists all cases. Iterate. For 3, remove each frame by the same root steps, first reaching a lambda in p if necessary. At the leaf the desired product is present. Substitution does not increase the number of frames.

### Exact sorting at corresponding terms

For every such pair,

    Γ ⊢R M:e     iff     Γ ⊢R N:e  and  Γ ⊢R C:q for some q .

The same equivalence holds with M replaced by P(N).

For the product P(N) use formation in one direction, inversion and [strengthening](../formal/FrontierResearch/Thin.lean#L116-L131) in the other, using isolation to recover e. This handles the leaf. For induction observe the following two equivalences at any body B:e in ordinary typing under y:A.

* The redex (λy:A.B) d has R sort e precisely when A has an R sort, B has R sort e under y:A and d has some R assignment convertible to A. Necessity follows by inversion, including the sorting of the introduction product. Isolation gives the exact sort at B. For sufficiency introduce with Πy:A.e, join just the domain with the actual assignment of d and apply.
* The application p (λy:A.B) has R sort e precisely when A and B have the preceding R sortings and p has some R assignment. For necessity invert the application and lambda. For sufficiency every R assignment of p converts to (Πy:A.e) → e by C099. It reduces to a product whose domain is convertible to Πy:A.e and whose return reduces to e. Join the domains and use the introduced lambda.

These two assertions use the displayed ordinary hypotheses. They apply equally with B′ in place of B. The only changing requirement is thus the R sort of the body. Use the induction hypothesis there and weaken C into the extension or strengthen it out, since the extra name is unused in C. In either direction the R sorting of A justifies the extension. This proves the equivalence. In particular an answer here does not require any preservation of R typing under a head step.

## Third test. Which direction is stable?

For the domain placement P(N) = N → C we have, for all the pairs of the second test,

    P(N) ⪯ M          and          M ⪯ P(N) .

For the return placement P(N) = C → N we still have

    M ⪯ P(N) .

To prove each comparison take the indicated pairs, allow arbitrary expansion of the right member, and include all known ⪯ pairs. Conversion holds by fact 3. Ordinary substitution preserves the pairs. For left reduction the indicated matching of the other side in fact 2 is allowed because of the right expansions. A left reduction in C alone on the P side uses fact 1. When a sort is requested, isolation forces e, so reduce the right member back to the displayed pair and use the exact sorting equivalence. The comparison continues with the same displayed pair.

It remains to respond at a product. If M on the left is a product then it is at the leaf, hence literally the corresponding P(N). Use that product on the right and the two returns are identical. With P(N) on the left in the domain case, fact 3 provides M ↠ L → C. Both returns are **the identical C**, whatever argument is supplied. These are all the challenges in the three assertions.

### A pointwise test in the remaining direction

For P(N) = C → N consider a left member P(N) and the corresponding M. Fact 3 gives a product C → L with L a reduct of N. An actual challenge at a compatible argument now requires N ⪯ L′ for some return L′ exposed on the right. If C is inhabited in ordinary typing, any successful comparison P(N) ⪯ M must answer this challenge. In particular when the product of fact 3 is the **first** product, any such return reduces from L, by head factorization. Right expansion then gives N ⪯ L. This necessity concerns the displayed pair. Neither the existence of a common reduct nor the exact sorting equivalence on the pair yields that comparison by itself.

## Fourth test. A single call is exact on the return side

Take C = e, N = (λy:A.B) d, M = (λy:A.e → B) d as in the second test. Then

    (e → N) ⪯ M     iff     N ⪯ B[d/y] .

Indeed the right computation first exposes e → B[d/y]. Supply e in the preceding necessity argument. Conversely use ordinary weakening (`Fits.move`) on N ⪯ B[d/y] by the fresh e declaration, lift under the product by codomain transport and use expansion on the right. This works even if N has no R typing. More generally the same proof works whenever C has an ordinary inhabitant and M's first product is exactly C → L for a reduct L of N, giving equivalence with N ⪯ L.

**Uniformly this remaining direction is equivalent to historical EP**, in ★ for EP there and in Ω⁺ for universal EP. It suffices even to require it in the empty context with d a closed normal monomorphic identity, A having a normal form and N,M,e → N all R-sorted. On failure use the [C096](../research/claims/C096.md) data at the lost contractum. B has R sort e under y:A, the assignment of d reduces from A and the indicated products have their mixed formations. Thus N and M have R sort e by domain joins. But N ⪯ B[d/y] would answer the first sorting request by an R-sorted reduct of that contractum. Conversely EP implies every comparison between convertible terms by [C112](../research/claims/C112.md#the-comparison). The local suffix in the reduction to C096 is unbounded.

Thus the two displayed presentations of an arrow agree exactly on sortability at the whole expression, even after the matched reductions. On the return side their behavior at just **one** input already includes the unresolved problem.

## Fifth test. The delayed paired loop no longer obstructs naming

Work in ★ and take the [eighth test of the preceding argument](2026-12-15-normal-names-for-declarations.md#eighth-test-independence-alone-does-not-suffice) verbatim. Its last calculation used

    N = J_F w t (λg:U. J_a w t (λv:V. g v t))
    M = J_F w t (λg:U. J_a w t (λv:V. Πx:g v t.★))
    A = Πw:★.Πt:w.Πb:N.Πz:M. z b .

Here J_F,J_a are closed and normal. The continuation clause of the second test applies twice with C = ★ and the domain placement. The arguments w,t of each J are the complete block before k. Thus N → ★ and M compare in **both** directions. Form

    A₀ = Πw:★.Πt:w.Πb:N.Πz:(N → ★). z b .

The domain rule at z, then codomain transport at b,t,w give both A₀ ⪯ A and A ⪯ A₀. This is a comparison under arbitrarily many later arguments and ordinary maps. The application z b in the body really uses the variable whose declaration changes. Both types are R-sorted, A by the original argument and A₀ by the literal application at N.

To represent A₀, abstract J_F,J_a as fresh names at their **normal assigned types** of that example. In the resulting expression Q the copies of N are normal and have R sort ★ by the same variable applications and introductions. Thus Q is normal of R sort ★. Write Z for these two declarations. Then

    (λZ.Πr:★.Q) J_F J_a

is a closed ordinarily sorted application tree, with first product Πr:★.A₀ for r fresh. This is the [sixth test for a declaration](2026-12-15-normal-names-for-declarations.md#sixth-test-an-arbitrary-sequence-of-product-exposures). If Six holds, the normal-subject conclusions over x:A₀ therefore hold. Transfer back to x:A by the first test. In particular a normal ordinary subject with an ordinarily sorted assignment has an R-sorted assignment convertible to the requested one, and a normal requested assignment itself is recovered. For the latter assertion join the transported assignment with the requested normal type and use reduction, including when that type is a bare sort.

The conclusion extends to any number of these changes in a telescope when the changed presentation has a simultaneous name construction. More explicitly one can work in ordinary convertible telescopes whose declarations are R-sorted in their respective prefixes. Given the comparisons from the represented declarations to the desired ones in each desired prefix, apply the [simultaneous answer theorem](../formal/FrontierResearch/ResidualCallSupply.lean) with the identity on variables. Indeed each comparison weakens into the final context, giving answers at lookup. In the other direction transport ordinary hypotheses by context conversion before invoking Six. No independence test is being imposed on the desired telescope. The obstruction to the **exact** assignment bounds for A stands. We bypass it by representing A₀ and transferring answers. It does not imply the existence of such a representation up to comparison for every declaration.

## Sixth test. The binder can occur in the function

Return placement admits a useful dependent version. Take ordinary sortings of A,D in Γ and Γ ⊢D d:D. In Γ,x:A,y:D take B:e by D. Then

    (λy:D.Πx:A.B) d    ⪯    Πx:A.(λy:D.B) d .

Here and below we identify reorderings by names when declarations do not depend on each other. In this display B may depend arbitrarily on **both** variables. Thus the redex on the right may use x in its function, and d may be a lambda.

Use this family with right expansion and previously known comparisons. Under a substitution transport the ordinary data. For a reduction while the left root is retained, match it on the right in the same position relative to the named parts. Context change restores the premises. When the root contracts the result reduces from the right member by contraction under the product, so the comparison holds by expansion. A retained root is an application, with no product challenge there.

For a sorting test at a retained root invert its R typing. The left sort is e by isolation. We have R sortings of D and, under y:D, of Πx:A.B. The latter gives A with some R sort, and B at e by isolation. Strengthen A out of the unused extension and exchange x,y for the body using exact variable substitution. The R assignment of d compares with D by inversion. Under x:A introduce λy:D.B at Πy:D.e, join at the argument and form the product at e. This answers with the right member itself. This completes the comparison. One may repeat the rule through arbitrarily many dependent product binders when D and d are available before them, by codomain transport and transitivity.

### If only the argument is independent

When A has an ordinary inhabitant we can omit the independence premise on D. More generally suppose the extended ordinary judgment for d:D is available, d belongs to the earlier scope and has an ordinary assignment there comparing with D after weakening. By confluence, take D ↠ D₀ with D₀ a reduct of that earlier assignment. The latter is sorted because it compares with a sorted type and, if a literal sort, must have an axiom by ordinary reduction to that literal. Hence D₀ is sorted in the earlier scope. Change the declaration used for B in ordinary typing. The preceding result with D₀ in place of D on both sides gives the comparison, then expand on the right to the original D. The new left term uses D₀ throughout.

For any ordinary a:A supply x with a. This gives the same d at D[a/x] in Γ. If D and the weakened D[a/x] were incompatible, both would reduce to product chains ending in distinct sorts by [C099, step 1](../research/claims/C099.md#proof). But the reduction of D to its own chain persists after substitution, with its terminal sort unchanged. This contradicts confluence. In particular one may take a = j A whenever A:e, using the closed ordinary inhabitant j:Πs:e.s from ★. This argument uses no claim of literal equality of expanded assignments or functionality of a general table.

## Seventh test. Both parts of the call can depend on the binder

Assume in ordinary typing

    Γ ⊢ Πx:A.D : s       Γ,x:A ⊢ d:D       Γ,x:A,y:D ⊢ B:e .

Write d[v] for renaming the distinguished x of d to v. Require

    (1)    Aσ ⪯ V     whenever σ is an ordinary substitution on Γ and Aσ ↠ V .

For example, any closed normal A qualifies. This condition concerns only the **outer** domain A. D need not satisfy it. Then

    (λf:(Πx:A.D).Πx:A.B[f x/y]) (λv:A.d[v])    ⪯    Πx:A.(λy:D.B) d .

The term on the left passes the whole argument function before x has been bound. Such a representation lets the supplied term d, its type D and the operator body B all use x. We include reductions changing different written copies of A in different ways.

### Contracting copies of an application

In Γ,x:A mark H = (λv:A.d[v]) x. Every [instance](../formal/FrontierResearch/ResidualCall.lean) of H with an R typing has an answer at the contractum for the given R assignment. Indeed let σ be the ordinary substitution on Γ in that instance. The written domain L is a reduct of Aσ. Inverting the application and introduction gives a body assignment in the extension by L and an assignment V to the actual with L ↠ V. The result assignment is below the instantiated body assignment. Now L ⪯ V by (1) and left reduction. [Substitution of an answer](../formal/FrontierResearch/ResidualCallSupply.lean) and left reduction give the claim. Thus H satisfies C112's Returns.

It follows that for any [marked step](../formal/FrontierResearch/ResidualCallMark.lean) from a D-typed S to S′ at this origin we have S ⪯ S′. Include all these pairs, their right expansions and established comparisons. They are convertible. Use Mark.move for substitution and [Mark.project](../formal/FrontierResearch/ResidualCallCross.lean) for left reduction, using ordinary subject reduction for the next pair. An R sorting is preserved exactly by [keepSort](../formal/FrontierResearch/ResidualCallCarry.lean). If S is a product then S′ is a product with a marked step on the return in the old extension. An ordinary argument with compatible assignment can be converted to the old domain by generation, which also gives an ordinary typing of the return. Instantiate the marked step by [Mark.inst](../formal/FrontierResearch/ResidualCallSub.lean) with the identity step on the argument. This supplies the return comparison. All choices here may first reduce the right expansion to S′.

### Compare before the outer step too

After an ordinary map from Γ into Δ, take A₁,A₂,A₃ to be independent reducts of the image of A. Take D₁,d₁,B₁ to be independent reducts of the lifted images of D,d,B. Use the pairs

    S = (λf:(Πx:A₁.D₁).Πx:A₂.B₁[f x/y]) (λv:A₃.d₁[v])
    U = Πx:A₃.(λy:D₁.B₁) d₁

with right expansion and established comparisons. Ordinary subject reduction and context conversion retain the ordinary premises with any of these copies of A, so S and U have D sort e. They reduce to convertible products. This family is preserved by ordinary substitution. Any step retaining S's root can be matched by updating the displayed data and reducing U as necessary. In particular substituting the inert f x for y creates no possible step not arising from B₁. Neither f nor x in that image can be a lambda, even under further binders. See [C077](../research/claims/C077.md#a-substitution-lemma).

At a root step the left reduct is

    Πx:A₂.B₁[((λv:A₃.d₁[v]) x)/y] .

First change A₂ to A₃ by the domain rule using (1) and left reduction. Now the inserted redex under x:A₃ is an instance of H by extending the map on Γ by x itself and using ordinary conversion. Its contraction is a marked step. Apply Mark.inst with the identity step on B₁ and this contraction at y. The ordinary assignment required at D₁ follows from the ordinary premises. Thus the displayed body compares to B₁[d₁/y] under x:A₃. Expand on the right and lift in the codomain of the product. This proves the required comparison after the root step.

At a sorting request on the uncontracted S, the requested sort must be e. Invert the R proof.

* Πx:A₁.D₁ has an R sort. In particular D₁ is R-sorted under x:A₁.
* With f at that product, Πx:A₂.B₁[f x/y] has an R typing. Invert its formation and use isolation to get B₁[f x/y]:e by R in the further extension by x:A₂.
* The argument lambda supplies an R sorting of A₃, and d₁ has some R assignment convertible to D₁ under x:A₃. Indeed the introduction product for the lambda and the written type for f have a common reduct by application inversion. Compare corresponding codomains.

Both A₁ and A₂ compare to A₃ by (1) and left reduction. Use the first test to obtain an R sorting of D₁ under x:A₃ and R typing of B₁[f x/y] at e under f:Πx:A₁.D₁,x:A₃. For the latter use ordinary weakening of the comparison and R weakening of the new declaration's sorting past f.

Apply [whole-name inversion](2026-12-15-normal-names-for-declarations.md#first-test-invert-whole-names) with special name f x replaced by y in Δ,x:A₃,y:D₁. Every R assignment to f x is below D₁ by lookup and application inversion. It has no f and is given to y by reduction. All other declarations are unchanged. Thus B₁:e by R under x:A₃,y:D₁. Introduce at Πy:D₁.e, join domains with the indicated assignment to d₁, apply and form U:e by R. This gives the right member itself as reply. There is no application challenge at S before contraction. The comparison follows.

## Eighth test. Removing the hypothesis would solve EP

Even the following restriction of the seventh comparison **without (1)** is equivalent to historical EP in ★ and, using Ω⁺, to EP in all specifications. Take Γ empty, D = e, B = y. Require A:e by R with every reduct R-sorted at e and a normal form Y → Y as in [C096](../research/claims/C096.md). Require x:A ⊢R d:e. Ask for

    (λf:(A → e).Πx:A.f x) (λv:A.d[v])    ⪯    Πx:A.(λy:e.y) d .

Both sides have R sort e by direct typing. So does the left side's root contractum

    Πx:A.(λv:A.d[v]) x .

EP implies the comparison by C112 because the expressions are convertible. Conversely on failure of EP take A = X and d = C from C096, with h renamed to x. Its q = λu:Y.u has R assignment Y → Y. Its d[q/x] has **no R-sorted reduct**.

Reduce the left root and supply q. The left return (λv:A.d[v]) q has R sort e by reducing the assigned domain from A to Y → Y. The right member already is a product. No matter what reduct is chosen, its return at q reduces from (λy:e.y) d[q/x]. Every reduct of this last term is either below d[q/x] or still an application of the literal identity to a reduct of d[q/x]. In the latter case any R typing would give the operand R type e by inversion. Thus there is no reply to the sorting request after the application. This proves the equivalence. Even if the right product were chosen after seeing q the same loss holds.

The issue concerns the actual supplied later to the dependent return. An R sort of the whole product before that application cannot stand in for its reply. The C096 construction retains the arbitrary lower bound on the length of the local target in [C089](../research/claims/C089.md). We have neither failure nor a general proof. The [printed rule](../research/claims/C001.md) is separate.

## Next question

In the fifth test the visible product and the delayed product can be interchanged because the changed expression occurs in a domain and the return is untouched. The seventh test handles a binder-dependent argument, but it requires a hypothesis on the outer domain that need not follow just from its own sortings. Is there a way to represent a general R declaration using comparison in only the direction needed for transfer, without lifting a computation through such a dependent return?

These are informal arguments. Independent review covered tests 1–5 and 6–8. Following review the proof uses ordinary weakening explicitly, distinguishes transfer from exact bounds, and includes the inhabited-domain extension in the sixth test. No new kernel result is claimed.
