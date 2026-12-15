# A self-loop test at a single polymorphic identity

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7721067247) · [Problem](../research/problem.md)

**Result.** For any pure type system with e:e and the rules (s,e,e) and (e,s,e) for all sorts s, historical EP fails exactly if the [C033 argument graph](../research/claims/C033.md) has a directed self-loop at the closed polymorphic identity in the empty context. The [proof](#third-test-requiring-just-the-empty-context) also gives a [normal witness with three arguments](#fourth-test-a-permanent-loss-with-finitely-described-upper-witnesses) including finite evidence for the positive argument tests. Whether such a loop occurs remains open. In Ω⁺ this tests the universal historical question.

## Plan before investigation

The argument graph in [C033](../research/claims/C033.md) has a directed edge if one additional argument changes the outcome of a test. [C035](../research/claims/C035.md) forces arbitrarily late pairs of directed walks on failure, without requiring a return. Try to concentrate any [C109](../research/claims/C109.md) failure into one self-loop, with fixed normal term and type. Check its context, each prefix of the test and the availability of each argument in the right class. If possible decide whether this loop exists. Try to relate the result to the [infinite display](2026-12-15-first-bad-subterm.md) and to the original dependent substitution problem. Stop within eight unsuccessful tests.

## First test. A criterion for the edge

In any specification with e:e and the product rules (s,e,e) and (e,s,e) for every s, put

    H = ΠX:e.X → X                i = λX:e.λz:X.z
    G = H → e .

These closed normal terms have H:e, i:H and G:e in R. Use the [C037](../research/claims/C037.md#1-the-tests) conventions. In short, a triple is legal if its subject has its indicated ordinary type and that type has an ordinary sort. A subject handles a type if every reduct of the subject has a further reduct typed in R at some reduct of the type. Handling is invariant under conversion on either side. F(M) requires legality and handling at the end of every finite list of M arguments, including the empty list, after every permitted renaming. A permitted renaming goes into an R-valid context, preserving all ordinary and R judgments. The product choices at each argument are ordinarily sorted and convertible to the current type. Use the ordinary instantiated codomain after each application, allowing conversion at the end.

Take the classes L ⊆ U of C033, so L = F(U) and U = F(L). An edge from a triple v to w requires some L ⊆ M ⊆ U with w in U and v in F(M) but outside F(M ∪ {w}). The triples include the context and the assigned type. Upper means in U, lower means in L. A gap is upper but not lower. We recall four rules for these classes.

* They persist under permitted renamings, by composition. They admit changes of assignment to any ordinarily sorted convertible type in the same context. This uses ordinary conversion for legality and the same test lists in both directions.
* In an R-valid context, an upper argument handles its assignment by the empty test. At a literal sort with an axiom, any legal triple handling that sort in all permitted target contexts is lower, since there is no product choice.
* A fresh variable in a valid R context with its R declaration is lower. After renaming it is still neutral and handles its declared type. Applying a neutral handling head to a handling argument preserves neutrality and handling at the instantiated return by [C037 §2](../research/claims/C037.md#2-why-a-gap-must-expose-a-lambda).
* Applying a lower head to any upper list gives a lower term at the resulting ordinary assignment when this assignment is sorted. Indeed after any permitted renaming append any further upper list. Use the lower head's test with the renamed first list followed by the new list. If the final assignment is an unsorted top sort we can still conclude handling in all those contexts by stopping immediately.

**Lemma.** In any R-valid Γ, suppose g:G is upper and g i fails to handle e. Put

    v = (Γ,i,H)           w = (Γ,g,G)            M = L ∪ {w} .

Then v has a self-loop witnessed by M.

First v is upper. In a test against L, the empty list succeeds by its normal R typing. The first argument T has chosen ordinary type convertible to e. It handles that type, hence handles e. Ordinary correctness and conversion give T:e in D, with e:e available. The next requested type after supplying T is convertible to T → T. For a stop here, i T contracts to λz:T.z. Handle this lambda by taking an R-sorted further reduct of the domain at e for every domain reduction, then introducing at that domain. If there is a second argument b, the prefix i T b contracts to b, and the residual ordinary type is convertible to T and to the chosen type of b. This b is lower and therefore passes every remaining list over L. Confluence transfers handling back along the contractions.

The same proof gives v in F(M). The first argument cannot be w, since G is a product. For the second argument, any lower b passes the remaining M list since M ⊆ U. The one extra possibility is w itself in precisely Γ. Then the current type is convertible to G. Any next argument must have type convertible to H, which excludes w since the distinct normal products H and G are not convertible. Its return is convertible to e and has no further argument. Thus all remaining arguments are lower and the upper g suffices. This also covers stopping at g.

But after adding v, take the identity renaming of Γ and the list

    G, g, i .

The first triple at e is lower by normal R formation in every future. The product choices are the literal ones, and i G g i reduces to g i. This defeats handling at e. In particular this is a directed edge with coincident endpoints, not merely two walks out of a vertex. The extra w in M is a gap as well, since the lower test at g would admit the upper i.

## Second test. The loop in some context

Apply [C109](../research/claims/C109.md#theorem) to any failure of historical EP in the stipulated specification. There is an R-valid Γ, an R-sorted T:s handling s in every future, and upper triples

    F₀:T→e              d:T

with R typings there and F₀ d failing to handle e. Put

    A = T → e          g = λp:H. p A F₀ d .

A is R-sorted at e and lower at e. Indeed in every future each domain reduct of T has a further R sorting at s. Form the corresponding arrow into e by (s,e,e). The displayed g has R type G, and g i reduces to F₀ d.

To see g is upper, test with a first lower argument p′. Its chosen type converts to H. Use p′ on A, F₀, d, all upper after the permitted renaming. This gives handling at e. The test has no remaining arguments. For the empty test the fresh variable p at H is lower in the corresponding R extension and the body handles e by exactly the same reasoning. Lift each request on the body to an introduction at G after an R response. The normal H needs no repair. Thus the first lemma applies.

Conversely EP makes the graph empty by [C033](../research/claims/C033.md). This proves an equivalence for **each** such specification. It does not yet locate the loop in the empty context. The witness class M includes an actual triple at Γ. A renaming from the empty context to Γ is not a way to add the empty-context argument triple there.

## Third test. Requiring just the empty context

We prove a stronger statement below. Under the same assumptions on the table, the following are equivalent.

1. Historical EP fails in that table.
2. The graph has a loop at exactly (∅,i,H).
3. For some **closed normal** g with an R typing g:G, the triple (∅,g,G) is upper and g i fails to handle e.

In 3 the body of g can have the single occurrence of its parameter at the head with exactly three arguments, each closed and normal. The proof uses the [C088](../research/claims/C088.md) representation idea with a more restricted premise at every cast. As in the [fixed-call analysis](2026-12-15-first-bad-subterm.md#fourth-test-how-much-safety-can-the-two-operands-have), applying C088's conclusion without its sorting hypothesis would be invalid. We give the needed replacement explicitly.

The second test only gave a g depending on Γ. We will prove 1 ⇒ 3 by contraposition, assuming every such upper g passes i. The first test and C033 give 3 ⇒ 2 ⇒ 1. The proof works for any L ⊆ U satisfying both bound equations, using the corresponding definition of edges. For the direction from EP there can be no gaps for any such pair because all legal triples then pass all tests.

### Exact normal derivations

Temporarily restrict the common typing rules to derivations all of whose terms, types and declarations are normal. Include the common rules only, with no conversion or type reduction rule. In particular at each lambda one has the exact assigned product sorted by such a derivation. Call these N derivations. An N application has variable head by normality and generation. Weakening is immediate. Substitution of a neutral normal term with its exact N typing preserves these derivations by the usual substitution induction. No new redex appears, since the substituting head is a variable even below further binders. Here a neutral normal term is a variable with zero or more arguments.

**Lemma.** For an N judgment, send all variables to lower images at their specialized declarations by a D-typed substitution into an R-valid context. The realized subject handles its realized assignment in all permitted futures and is upper if that assignment is ordinarily sorted. In the variable-spine case it is lower if the assignment is sorted.

Induct on the N proof with all maps allowed. After any permitted renaming the substitution still qualifies. It suffices to pass the tests in the actual target after each such move. At an unsorted final assignment we assert just the empty test. The type resulting from each ordinary substitution has ordinary justification by the D substitution lemma.

* Variables use the hypothesis and axioms are literal. Weakening restricts the map. For a neutral application use the lower function on the upper argument. The assigned product is ordinarily sorted by correctness of types, as is its domain by generation, so the required membership conclusions are available. This proves the variable-spine assertion by the application rule for L above.
* At a product take a request on its two realized components. Get a further domain with its prescribed R sort by induction. Extend the target at this reduct and use the new variable as a lower image at the original realized domain by conversion. Obtain a further codomain with its prescribed R sort by induction. The original rule forms the product. There are no arguments at a sort.
* At a lambda do the same for the domain. In the extension the body induction answers a body reduction with a further R typing whose assignment reduces from the realized codomain. Request precisely that reduction from the codomain induction coming from the N product formation. Reduce the body assignment to the further R-sorted response, form the product and introduce. The N product premises can be read by inversion, or carried as component induction conclusions at a product through weakening. For a nonempty test, the first lower argument at a convertible type can be supplied directly as the new image at the realized domain. Use the body induction, with any remaining lower list by product injectivity and ordinary conversion, and transfer handling across the head contraction. The realized codomain has a sort by ordinary substitution.

This is the normal syntax version of [the application induction of C109](../research/claims/C109.md). Arbitrary R derivations of normal subjects may use nonnormal assignments in their subproofs. They have not been assumed to be N derivations.

### A closed test with three arguments

Let Z be a normal telescope with N declaration sortings, and E normal with an N proof of Z ⊢ E:e. Write q for closed normal actuals for Z. Require each qⱼ to have an R assignment convertible to the jth declaration specialized by its predecessors, and to be **upper at the specialized declaration**. These declarations have ordinary sortings by ordinary substitution. Define

    K = ΠZ.e          B = λZ.E           D = K → e
    r = λz:K.z q      g = λp:H.p D r B .

Empty telescopes are allowed. K and D have N sort e and B has N type K by the rules (s,e,e). These closed terms are upper at those assignments by the lemma. The R spine z q keeps each instantiated codomain exact by joining just the next domain with the actual assignment, reducing both to that join. Thus r:D in R. It is normal, and is upper. The empty response is its R typing, including after renaming. After one lower input z′ at K up to conversion, z′ q handles e since the q are upper. There can be no further arguments. This also holds when K itself is the sort e.

We have g:G in R with g closed and normal. It is upper. Its empty test uses normality and the R typing, and any first lower input passes the three upper arguments D,r,B. We have

    g i ↠ r B ↠ B q ↠ E(q) .

Thus if no witness to 3 of the stated three-argument form exists, **E(q) handles e** in the empty context for all such data. In particular it has a reduct R-sorted at e. We have derived this implication solely for N proofs with upper supplies.

### Why the weaker premise suffices at every cast

Use the [representation in C088 §§2–3](../research/claims/C088.md#2-a-change-of-type-in-normal-syntax). Its generic R assignments and judgments can all be required to have N derivations. Its closed normal actuals can be required to be upper at their specialized declarations. We check the extra invariants, rather than applying a representation theorem assuming unrestricted ClosedSpecializes.

Keep the two parts Z,Δ′ of the generic context. Only the older Z receives closed actuals q. All generic declarations have N sortings. Given an ordinary typing in the local context Δ represented by Δ′(q) reducing pointwise to Δ, extend the older parameters as needed to obtain an N typing m′:T′ in the generic context, specializing by reduction to the old subject and type. As in C088 require a generic N sorting of T′ unless the original type is a bare sort with no axiom. For a literal assigned sort require the generic assignment to be exactly that sort.

For the change of assignment, start with N judgments m′:X′, X′:p and Y′:s in Z,Δ′ with X′(q) ≡ Y′(q). Put

    X = ΠΔ′.Π_:e.X′           Y = ΠΔ′.Π_:e.Y′
    C = ΠZ.X                  c : C → Y .

Here X and Y have N sort e in Z by (e,p,e), (e,s,e) and the (t,e,e) rules. C has closed N sort e. The new c goes after Z and **before** Δ′. Put

    q_c = λz:C.z q .

Use the three-argument test just proved on Z,X,q. It gives X(q) ↠ V with closed R sorting V:e. In the context z:C use the R spine z q at X(q), then reduce its assignment to V. Thus q_c has R type C → V, convertible to the requested C → Y(q). This supplies exactly the [sorting used in the cast](../formal/FrontierResearch/NormalTelescopeCast.lean#L16-L34). There is no claim of an N proof for the actual.

Moreover q_c is upper at C → Y(q). In every permitted future it is normal with an R assignment convertible to this target. For the empty test join the assignments and reduce the R assignment. Given a first lower argument z′ at C up to conversion, z′ q is lower at X(q) by the old upper actuals. This type is ordinarily sorted by specialization, and convertible to Y(q). Therefore z′ q passes **all** remaining lower arguments. The head contraction gives exactly this test for q_c. Additional ordinary product choices do not affect the calculation.

In the new generic context the neutral normal term

    c (λZ.λΔ′.λ_:e.m′) Δ′ e

has N type Y′. The argument in parentheses is closed with exact N type C by formation and repeated introduction. The variables of Δ′ are supplied at their declarations and the sort e is supplied to the unused dummy parameter. This last substitution into an unused codomain leaves normality unchanged. The term has variable head and specializes by reduction to m′(q). Thus one more parameter preserves **both** invariants. In particular the use of the three-argument test is on the old Z only.

For completeness the other cases in the enriched ordinary induction of C088 are as follows.

* At axiom and product retain the same sorts and rule, using N formation at the represented domain and represented codomain. If the output is a bare sort having an axiom, its N sorting is given by that axiom. At lookup use the represented declaration. In case its original type is a literal sort, use the change of assignment just proved when necessary. A literal type of a declaration has an axiom by validity. Weakening restores the additional represented declaration.
* At introduction represent the two formation premises and the body, changing its assignment to the exact represented codomain by the cast. The resulting product and lambda have N derivations. At elimination represent the formation premises of the assigned product and the two application premises. Cast **both** function and argument to neutral terms at the represented product and domain. The application is normal with its exact assigned codomain, and [substitution of the neutral argument](#exact-normal-derivations) gives an N sorting of this assignment. Its specialization reduces to the ordinary assigned type by compatibility with substitution. Cast to the exact literal sort if required. Such a literal return has an axiom by ordinary substitution on its open sorting.
* At conversion use the represented target sorting and the cast. If the old assignment is a literal sort without an axiom, conversion to a sorted target is impossible by confluence and ordinary subject reduction. Otherwise the cast premises hold. The same convention about literal outputs applies.

The ordinary input can be enriched with formation premises at application and introduction by the regularity argument of C088 before this induction. Weakening across parameter insertions only renames old N proofs. Older closed actuals and their assigned specialized declarations do not change when more are appended. All choices concern finite derivations, with no bound on either local or parameter lengths.

### Closing the proof

Still assuming absence of 3 with the three-argument restriction, represent a closed ordinary sorting W:e starting with empty parameters and locals. We obtain N data and upper actuals with E(q) ↠ W. Thus W handles e by the same test. Every closed ordinary sorting at e has an R-sorted reduct at e.

If EP fails, take [C109's loss](../research/claims/C109.md#theorem) in its R-valid Γ. It gives an ordinary n:e there with **no** R-typable reduct, by ordinary subject reduction on the displayed failure. In the empty context ΠΓ.n has ordinary sort e. A sorted reduct of this closed product would type a reduct of n in Γ by R. Indeed the reduced binders are successive reducts of the actual declarations. Invert their R formation and move the codomain derivations back to the original declarations by exact R substitution of the variables, reducing each variable's assignment to the required reduct in its prefix. This works for empty Γ as well. Contradiction. No sort of a reduced declaration was assumed to be a sort of the original one.

This proves the promised equivalence. In particular in Ω⁺ it is equivalent to **universal** failure by [C092](../research/claims/C092.md), and in ★ it tests failure in ★ alone. The statement about an empty context did not follow simply by closing the earlier open tester over Γ. The three arguments D,r,B encode the entire context in the representation.

## Fourth test. A permanent loss with finitely described upper witnesses

Independent review suggested a strengthening. Take condition 3 of the preceding test. Require a reduct n of g i **with no R-typable further reduct at any assignment**. Require the same three arguments D,r,B, and in the sequence q require each qⱼ to have form

    λz:Cⱼ. z q₁ … qⱼ₋₁

with Cⱼ closed normal of N sort e. These requirements still give an equivalence.

Indeed assume instead that every reduct of each such g i has some R-typable further reduct. In the contraposition proof use the three-argument test only at the next cast's X and at the final representation of a closed product below. At a cast we need just one R-typed reduct V of X(q). This time we know X contains a dummy binder so X(q) is a literal product. V is a product too. Invert its R typing to obtain a sort t there. Use (e,t,e) to assign C → V a sort and introduce q_c. Its ordinary target C → Y(q) and its upper proof are unchanged. This is precisely the required form for the next actual, with all old actuals used in their previous order. At the end any R typing of a reduct of ΠΓ.n contradicts C109 as before. Thus even the stronger failure must occur. Conversely a reduct refusing every R typing forbids handling e.

In particular the universal quantification in the definition of upper membership need not be checked by an unbounded search for these witnesses. The following data certify the positive part.

* A finite telescope Z and a body E with N formation proofs at the indicated sorts.
* For each successive qⱼ, its displayed literal form, the N sorting of Cⱼ and an N derivation of Xⱼ:e in the earlier telescope Zⱼ, with Cⱼ = ΠZⱼ.Xⱼ.
* A direct closed R assignment for qⱼ convertible to its specialized declaration. As in the construction, require that declaration to be convertible to Cⱼ → Xⱼ(q₁,…,qⱼ₋₁). Supply finite conversion paths.

Use the previous upper proof inductively. For the empty test of qⱼ use its normal R typing and join of assignments. For a first lower argument use the earlier actuals. Thus these finite data imply the required upper memberships for **every** tight pair of classes at once. In the contradiction proof only finitely many such data are built, since it starts with an ordinary derivation of ΠΓ.n. The witness g and these certificates can therefore be taken independent of the pair. The remaining negative assertion quantifies over all further reductions and R assignments. There is no finite bound from this argument.

## Fifth test. Exactly which additions change the answer?

Write v = (∅,i,H) and w = (∅,g,G) for the last witness. For every tight pair L,U the following table is forced.

| Test class M | v in F(M) | w in F(M) |
| --- | --- | --- |
| L | yes | yes |
| L ∪ {v} | yes | no |
| L ∪ {w} | yes | yes |
| L ∪ {v,w} | no | no |

The first test of the note proves both entries for v in the rows involving w. For M = L ∪ {v}, argue by induction on list length. The empty and one-argument cases work as before. At the second argument a lower term passes the remaining upper list. If that argument is v, contracting i T i leaves i at a type convertible to H and the remaining list is strictly shorter. The added v can only occur in the empty target context. This proves the entry. For w there is at most one argument since G = H → e. It cannot be w again. Adding v immediately defeats the test by g i.

Thus v → v, v → w and w → v are all edges. The edge w → w is impossible for **any** background since w cannot be the argument at H. The loop at v has a single extra triple w above L as its background. Over L alone adding v never changes the verdict at v. This calculation was suggested in the graph review.

The table explains a limit of this argument. Restricted to these two choices alone the decisions to accept v and reject w agree with both answers for L ∪ {v}. There is no finite contradiction in this table. To make that decision globally one would need to check other upper terms as well.

## Sixth test. Where a gap first enters the list

Use the particular witness of the fourth test. Since g i and r B are convertible, r B fails to handle e. Thus r:D and B:K are both gaps. A lower r could take the upper B. An upper r could take a lower B. Either way the call would handle e. Likewise some qⱼ is a gap. Otherwise the upper B accepts the whole lower list q, and r B ↠ B q. The list cannot be empty.

At the first such j, **all the arguments in the body of qⱼ are lower**. Moreover Xⱼ(q₁,…,qⱼ₋₁) handles e in every future, since its closed N abstraction over the earlier telescope is upper and takes these lower arguments. Nonetheless qⱼ need not be concluded lower from these facts. Here is the precise demand left over.

Because qⱼ is not lower there is some permitted future with a failing upper list there. The empty list succeeds. Its first upper argument a has type Cⱼ up to conversion. Then

    a q₁ … qⱼ₋₁ : Xⱼ(q₁,…,qⱼ₋₁)

is **upper** there. Indeed after any further permitted renaming append any lower list to the renamed prefix of lower arguments and apply upper membership of a. If the failed test stopped here the empty test of this result would suffice, using the head contraction and conversion at the specialized type. Thus it continues with a nonempty upper list, and the displayed result is itself a gap. In particular a cannot be lower, since a lower head on this upper prefix would still be lower. At least one argument of the remaining list is also a gap, since the displayed upper result passes every lower list. The first exceptional index j may depend on the pair. It is the additional arguments after the old actuals that prevent concluding lower membership at this first j. This is valid also for j = 1.

In particular the failure forces two distinct interactions. On the outside just one application of g to i suffices, in the empty context and with both subjects normal. Inside the list even replacing the first exceptional actual by code applying a variable to **only lower arguments** does not address the subsequent tests on its return. This is also why a terminating recursive check of just the prefixes would require another justification.

## Seventh test. Start specifically from a persistent display

This graph argument separates an issue in the [first-subterm test](2026-12-15-first-bad-subterm.md#fourth-test-how-much-safety-can-the-two-operands-have). Suppose the head tree succeeds in some ordinary typing, erase sorts to ★ and close with the usual inhabitant as there. Start the construction for this W:★, taking W already a literal successful product. At a cast try to obtain any R-sorted reduct of X(q).

* If all required casts succeed, the final g i reduces to W, preserving the location of the infinite display in a reduct.
* At the first unsuccessful cast use the three arguments for that **earlier** X and q. Then g i reduces to the product X(q) with no R-sorted reduct. Since all its reducts are products this also excludes any R typing of them. This second alternative gives no display.

These are classical alternatives on finitely many stages, allowing for the earlier choices of R witnesses. There is no claim of a decision procedure. In both cases the operands are upper and normal in the empty context with the positive certificates of the fourth test. The [paired-binder example](2026-12-14-head-test-limit.md) precludes inferring the display at every possible lost product just from the resulting typing information.

## Outcome

**Historical EP remains open.** For every specification with the stated mixed rules a failure is equivalent to the directed loop at one fixed triple, and forces a witness with the stronger properties of the fourth test. The argument is informal. Two independent readings checked the graph and representation parts respectively. The first pointed out the literal-sort legality condition and the two opposite edges. The second checked the ordering of the casts and suggested the strengthening to absence of all R typings below a reduct. No Lean result is claimed for this new equivalence. The distinction from the refuted printed rule is unchanged.

This ends the attempt to decide the loop by considering its two vertices alone. There is a next question about the **syntactically specified** list in the fourth test. Each step of the list supplies a normal function that only applies its parameter to the preceding list. Can one show that applying the N abstraction B to that list always gives a cofinally R-typable term, or exhibit one whose application has a reduct with no typable future? An arbitrary theorem about the admissibility of each earlier call in isolation would still have to justify the dependent types of the subsequent arguments.
