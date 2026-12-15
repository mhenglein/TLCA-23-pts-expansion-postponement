# Joint use of closed functions

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7722956834) · [Problem](../research/problem.md)

## Plan before investigation

The [identity self-loop](2026-12-15-identity-self-loop.md) uses a fixed polymorphic identity but also an arbitrary function of a fixed type. The graph test of [C033](../research/claims/C033.md) admits arbitrary ordinary terms. Seek a finite stock of closed R-typed normal functions and sorts, per finite table, such that historical failure forces a bad interaction **using only applications** of members of that stock. Try to prove closure of the stock under joint use. Check [C024](../research/claims/C024.md) for transfer back to arbitrary tables, [C088](../research/claims/C088.md) for the open telescope and [C109](../research/claims/C109.md) for the distinction between a sorted expansion and handling. Check the two-branch head test and its paired-binder control independently. The first risks are unavailable sorts and unavailable products. The next is whether abstracting one more variable requires unboundedly many new functions. Stop within eight unsuccessful tests.

## First test. Allow an input for every sort

Let S be finite. Add a fresh e with e:e and product rules (p,e,e) and (e,p,e) for every p including e. For each old sort s **with no outgoing axiom** add s:e. Call this tentative specification S₀. Each sort now has an assigned sort. There is no assumption that the assignment is unique. No product of two old input sorts has acquired a new rule.

Every expression occurring as a subject of an ordinary S judgment, and every declaration in its context, avoids e and the old sorts with no outgoing axiom. Indeed each written subterm, including a domain annotation, has an ordinary typing in its own scope. The only way to type a literal sort requires an axiom out of it. This assertion concerns subjects. Their assigned types can themselves be untyped sorts.

This does **not** imply reflection of R on the indicated syntax. Take just a:s as old axiom, no product rules and such a top sort s. Then λx:a.a is typable with product Πx:a.s in S₀, since its formation uses (s,e,e), but is untypable in S. The new axiom on an absent sort has been used in a body assignment.

**Repair.** Use two fresh sorts e,h, with e:e and h:h. Add s:h at each old top sort. Add (p,e,e) and (e,p,e) for every p, including e and h. Add no other entries. Write S′ for this table. In particular **there is no (p,h,r) with p old**.

Say a term is clean when it uses no fresh sort or old top sort. An R judgment of S′ with clean subject and clean context is an R judgment of S, and its assignment is either clean or a literal old top sort. Use induction on R proofs, including context formation, with explicit domain and codomain sorting premises at introduction. At an axiom the input is clean, so only an old axiom can apply. Lookup uses the clean declaration. At product formation both input sorts are old by induction on the two fields. Only old rules can apply. At application the product assignment of the function must be clean, so its substituted result is clean. Reduction of an assignment preserves the alternatives. Weakening and context extension are immediate.

At introduction the domain has an old sort p. The body assignment B is clean or a literal old top sort. In the first case induction on its sorting suffices and the formation rule is old. In the second case B can only have sort h in S′, impossible by the missing rule above. This proves reflection including the entire assignment. The explicit-premise presentation follows by inverting the R product sorting. The same argument need not hold for arbitrary expanded assignments in ordinary typing.

Thus historical EP in S′ implies historical EP in S. Apply it to the transported ordinary judgment and reflect the R answer with its reduction from the requested type. For the possible final expansion the requested type is either an original literal sort or itself an ordinary S subject by correctness of types. In the first case reduction from a literal sort forces equality. In the second case reflect its R sorting too. One can use the same argument just at literal sorts. By [finite support](../research/claims/C024.md) it therefore suffices for the universal question to use **finite** tables with all the mixed rules at e and at least one axiom out of every sort.

## Second test. What one application needs

From now on work in any finite table where every sort has an axiom and e:e, (p,e,e), (e,p,e) hold for all p. This includes ★ and the S′ above. Write ρ(p) for one sort with p:ρ(p). Use ↠ for compatible beta reduction. Arrows are products at unused binders.

An applicative expression is a tree of applications with variables or specified closed atoms as leaves. An atom is an ordinary PTS expression with one designated R typing, closed and normal on both sides. The same expression may occur with different typings. We will give a finite stock of atoms. In an ordinary context carry the following **finite data** for an applicative expression t:T.

* A variable enters at its declaration. An atom enters at its designated typing.
* Ordinary conversion can change the assignment to an ordinarily sorted convertible term. The new assignment and the ordinary side proof need not be applicative.
* Combine f:Πy:C.D and a:C, giving f a:D[a/y]. Require ordinary sortings C:q and D:r in their respective scopes, with a product rule (q,r,s). Require two additional applicative expressions with data of their own in the context **before** y,

      c : e → q                   v : Πy:C.e → r
      c e ≡ C                     v y e ≡ D .

  For the second comparison weaken v under y. These two expressions are side premises, absent from f a. Require finite trees, including for the side premises.

All the types used here are ordinary types. By correctness and the axiom assumption they have sorts. Data weaken by renaming, including in all side trees. The dummy e lets us form a family returning r even when there is **no rule** with q and ρ(r) as first two entries. A variable application with arbitrary converted product need not provide the two extra expressions automatically. We will construct them during translation.

For fixed A:p put

    ⟦A⟧T = Πx:A.e → T

binding x in T. Both ⟦A⟧T and e → T have sort e whenever T is sorted in the corresponding scope. We want to turn data for t:T under x:A into data for a function b:⟦A⟧T with

    b x e ↠ t

in the extension, weakening b. In particular at f a the recursive call must be possible at c and v as well. A problem would arise if producing their new data required further abstractions on larger terms.

## Third test. Five templates

Use these closed atoms. Names on the left stand for full PTS terms. Take all the indicated sort choices, using the chosen axiom for a sort parameter and using the mixed rules for the additional products. In the displayed types read each initial lambda binder of the term as a product binder with the same domain.

    I = λA:p.λx:A.λd:e.x
    K = λA:p.λB:q.λb:B.λx:A.λd:e.b

Their types after the last displayed binder end with A and B respectively. The final dummy makes even the first two abstractions over arbitrary sorts possible. For each (q,r,s) take

    P = λC:q.λV:⟦C⟧r. Πy:C.V y e
    L = λC:q.λV:⟦C⟧r.λb:⟦C⟧(V y e). λy:C.b y e

where ⟦C⟧ here binds y. P returns the sort s. In L the part after b has type Πy:C.V y e, of sort s, so the product over b uses (e,s,e). The same input rule (q,r,s) justifies both the literal product and the returned lambda. All terms and their assigned types are normal.

Finally for any p and (q,r,s) use an atom S with the following five parameters, read in order. In ⟦A⟧ the binder is x. Put Cₓ and Dₓ(y) for the displayed open terms, **not** beta redexes.

    A:p
    c:⟦A⟧(e → q)                        Cₓ = c x e e
    v:⟦A⟧(Πy:Cₓ.e → r)                  Dₓ(y) = v x e y e
    f:⟦A⟧(Πy:Cₓ.Dₓ(y))
    g:⟦A⟧Cₓ

    S = λA.λc.λv.λf.λg.λx:A.λd:e.f x e (g x e)
    S A c v f g : ⟦A⟧(Dₓ(g x e))

The omitted annotations are exactly the five given domains. Indeed Cₓ:q and Dₓ(y):r by applications of variables. Hence the ordinary product passed inside f uses the given rule. The result type before abstracting x,d is v x e (g x e) e, formed in that scope. No input comparison here needs conversion. This proves the claimed closed R typing with normal assigned type also in the dependent case. These five templates do not yet explain how to equip their own uses with all the data from the second test.

## Fourth test. Closing the stock without an infinite tower

Give each template atom a number n of initial arguments whose **applications we will build directly**.

| atom | I | K | P | L | S |
| --- | --- | --- | --- | --- | --- |
| n | 1 | 3 | 2 | 3 | 5 |

A smaller number than the number of leading products of the assigned type is intentional. Write the assigned type of any such atom G through this prefix as

    Πu₁:C₁. … Πuₙ:Cₙ.T .

For each 1 ≤ j ≤ n let Tⱼ be the entire type remaining immediately after binder j. In the open prefixes use the actual R product formations, with Cⱼ:q and Tⱼ:r and the corresponding rule at this product. Introduce two more closed atoms

    Gⱼᵈ = λu₁:C₁. … λuⱼ₋₁:Cⱼ₋₁.λd:e.Cⱼ
    Gⱼᶜ = λu₁:C₁. … λuⱼ:Cⱼ.λd:e.Tⱼ .

Use the same prefix products for their assigned types, ending with e → q and e → r respectively. These are R typings. The dummy arrow has sort e and all subsequent outer formations use the mixed rules. The atoms and types are normal. Give **both** new atoms number j−1 and repeat. At zero add nothing by this operation. Thus the recursion is finite, of depth at most five. Include the assigned type of each atom as a further leaf with a designated R sorting, and all sort axioms as leaves. No iteration of this last instruction is necessary, as the type of the new leaf is a sort. This completes the stock. Counting occurrences before deduplication, each initial instance generates aₙ = 1 + 2 ∑ⱼ₌₀ⁿ⁻¹ aⱼ = 3ⁿ atoms including itself, before adding the type leaves and sorts. Thus at most 243 are needed per instance.

**Prefix lemma.** For every generated atom G numbered n, one can build data for its application to any j ≤ n inputs with data at the successive ordinary domains. Use ordinary conversion as needed to give them those domains. Take the literal instantiated remainder as assignment.

Induct on n, building the spine from left to right. At step j use the data already obtained through j−1. The application uses the product with domain Cⱼ and remainder Tⱼ, at the preceding actuals. Get its two additional data by applying Gⱼᵈ and Gⱼᶜ to exactly the same j−1 preceding actuals, using the induction hypothesis. The resulting types are e → q and Πuⱼ:Cⱼ.e → r after specialization. The two required comparisons hold by the head contractions on the prefix, the last parameter when present and the dummy. Ordinary substitution supplies all the side sortings, regardless of any redexes created in the types. This proves the lemma.

In particular the lambda on uⱼ of Gⱼᶜ remains **unapplied** when supplying that side tree. Storing just the value of the codomain at its last input would lose the decrease. Requiring prefix closure all the way to the last dummy binder would also lose it.

## Fifth test. Abstraction repeated at arbitrary depth

Suppose an ordinary context Γ,x:A is given with A:p. Keep in Γ an applicative A′:p with data and A′ ↠ A. For every older variable z:B in Γ keep such data for some B′:q in its declaring prefix with B′ ↠ B and B:q. Then for **any** data tree t:T in Γ,x:A there is an applicative expression b with data in Γ at ⟦A⟧T, satisfying

    b x e ↠ t

in Γ,x:A. Use names fresh from all expressions. The assignment uses the original A and T.

Induct on the data tree. When invoking the prefix lemma at generated atoms, convert inputs to its required ordinary types. These types are sorted by specializing the formation proofs at earlier arguments in order. The output ⟦A⟧T is sorted by correctness of the input typing and the mixed rules.

* For x use I A′. For an older variable z:B use K A′ B′ z. At a closed atom use the same K construction with the type leaf of the atom, or the appropriate literal sort if the atom is itself a type leaf. Choose the instance of K at the relevant two sorts. These instructions work also at the auxiliary atoms created in the fourth test. The results have the required assignments up to conversion and contract as claimed.
* At an ordinary conversion use the same b with a converted result. Under the two added binders the old and new assignments remain convertible.
* At application write the four induction results for c,v,f,a as c′,v′,f′,g′. Use

      S A′ c′ v′ f′ g′ .

  To check its types at x, the domain c′ x e e reduces to c e and thus converts to C. The return v′ x e y e reduces to v y e and thus converts to D. Consequently the supplied families fit the domains of S, including the binder for y in the type of v′. More explicitly c′ has type ⟦A⟧(e → q). After converting it for A′, the prescribed domain for v′ is ⟦A′⟧(Πy:c′ x e e.e → r), convertible to ⟦A⟧(Πy:C.e → r). Next use both comparisons at f′ and the domain comparison at g′. The final ⟦A′⟧(v′ x e (g′ x e) e) converts to ⟦A⟧(D[a/y]) by compatibility, since g′ x e ↠ a. This handles **dependent** returns. The subject equation follows by contracting to f′ x e (g′ x e), then reducing the two parts.

This argument abstracted a tree whose side premises had their own data, and **returned the same kind of tree**. It did not recursively analyze the derivations of the ordinary side sortings or of the stock itself. Thus the conclusion can be abstracted again with no increase of the stock.

## Sixth test. Translate every ordinary term

Use the ordinary presentation with explicit formation data at both introduction and application, justified in [C088 §3](../research/claims/C088.md#3-normal-representatives-of-ordinary-judgments). In any ordinary context supplied with the older-variable data of the fifth test, the following holds.

    Γ ⊢D t:T    implies    there is applicative u:T with data and u ↠ t .

Here the conclusion uses the **exact ordinary assignment**. It makes no claim that every assignment can be given by R. Prove it by induction on the enriched derivation. At a variable use its leaf, at an axiom its sort leaf. Conversion and weakening use their counterparts on the data. In the three other cases write C:q, D:r under y:C and (q,r,s) for the formation information. Translate C to C′:q and extend the data on the context by this choice. Translate D under y to D′:r and abstract it by the fifth test to V:⟦C⟧r. Thus V y e ↠ D′ ↠ D.

* At product use P C′ V by the prefix lemma. Its result has type s. Subject reduction here is the raw contraction to Πy:C′.V y e and then to Πy:C.D.
* At introduction translate the body under y at D. Abstract that translation by the fifth test to b:⟦C⟧D. Use L C′ V b. The third input requires ⟦C′⟧(V y e), convertible to ⟦C⟧D. The returned product converts to Πy:C.D. The term contracts to λy:C′.b y e and hence to the original lambda, including its domain.
* At application translate the other premises to f′:Πy:C.D and a′:C. Use the application constructor of the second test with c = K₃ᵈ e C′ and v = V. Here K is taken at e,q and its third domain atom is λA:e.λB:q.λd:e.B, numbered 2. The extra data exist by the prefix lemma and abstraction. Both comparisons hold by reduction. The assignment D[a′/y] converts to the desired D[a/y], ordinarily sorted by substitution. The term f′ a′ reduces to the original application.

The different uses of a translation of C need no agreement beyond the given equations. Conversion is ordinary throughout this induction. The context data always exist. Start empty and process each declaration in order by the just-proved theorem on its ordinary sorting, which needs data only on the preceding declarations.

**R consequence.** In an R-valid context, any expression with data at T admits an R assignment reducing from T. At the ordinary conversion node join the returned assignment and the new requested type. At application the returned function assignment is a product. Join its domain and the argument assignment, keep its codomain, and apply. At a leaf use its R proof or lookup. This argument ignores the side trees. In particular in the empty context the translated subject of a sorting at s has exactly that R sort. This conclusion concerns the applicative expression before contraction.

## Seventh test. Directly use the finite stock

Here is a closed grammar over the atoms of the fourth test. For each rule (q,r,s) put C = c e, D(y) = v y e, and F = Πy:C.D(y), in the indicated scope. Use the additional fixed term

    J = λc:e → q.λv:Πy:C.e → r.λf:F.λd:e.λa:C.f a .

This atom is normal and has an exact R proof with normal assignments. Its last lambda has type F of sort s, the preceding dummy makes e → F of sort e, and the remaining products use the mixed rules. In particular no rule on the pair s,s is needed.

A tree is a leaf from the stock with its designated typing, or an internal node

    Node(c,v,f,a)    denoting the term    J c v f e a .

Here c,v,f,a must be earlier trees whose ordinary assignments are convertible to e → q, Πy:c e.e → r, Πy:c e.v y e, and c e, respectively. Take them in order, employing the literal sortings from the parameter telescope of J after each ordinary substitution. The node's assignment is v a e. No variables, extra application constructors or other constants occur in the grammar. The fixed dummy e is supplied by the node itself. Finite conversion paths suffice to witness the side conditions. All trees have an ordinary typing at their indicated type and an R typing at a reduct of it by the application argument of the sixth test.

**Lemma.** Any closed ordinary t:T is the reduct of such a tree with an assignment convertible to T. First use the translation of the sixth test. Now compile the data into the grammar by induction on the **whole** finite data tree. Conversions leave the tree unchanged. At an application compile all four premises, including the side data. The new C converts to the open constructor's original domain because the compiled c reduces to the old c and c e converted to that domain. Likewise for D(y). Thus all four inputs fit. The assignment converts to the original instantiated return. The node contracts to the application of the last two children, which reduces to the original subject. This proves the lemma. An assignment convertible to a sort can always be reduced to that literal sort by confluence.

**Theorem.** In each fixed finite table of the second test, historical EP fails if and only if there is a tree with assignment convertible to e and a reduct of this tree **none of whose reducts has any R typing**. This can be required with that first reduct a literal product. Each such tree has R type e at the start.

To see this use the [two upper lambdas theorem of C109](../research/claims/C109.md). Failure gives an R-valid context Γ and an ordinary term n:e there with no R-typable reduct. Indeed the contracted body in that result has type e and reduces to n. The closed ΠΓ.n has ordinary type e by the mixed rules. If necessary add an unused binder at e **innermost** to ensure a product. Every reduct keeps the shape ΠΓ′.Πd:e.n′, with the context and the subject reduced pointwise. Any R typing would, by product inversion, type n′ there. In the original Γ give every old variable its reduced declaration by lookup and R assignment reduction, in order, and supply e for d. Exact R substitution then types n′ in Γ, impossible. Use the lemma at this closed product. Conversely ordinary subject reduction and historical EP give exact R type e to every reduct of a tree of this sort. This proves both directions.

The first test and finite support show that the absence of these trees in all the indicated tables implies universal historical EP. The argument for a fixed qualifying table does not move a nonfunctional derivation to a functional one. The stock is finite **per finite table**, with bounded templates even as the table varies. Tree size is unrestricted. In particular the product closing Γ does not impose a length bound on Γ.

This test also sees the [two-branch obstruction](2026-12-14-head-provenance.md). In the indicated tables, close an ordinary successful first product over its context as above, using a dummy of sort e if needed to get final sort e. That product has no R-sorted reduct in any context, so the compiled tree fails with the display still present in the selected reduct. The direction from general failure in the theorem used no such display. In the [paired-binder control](2026-12-14-head-test-limit.md) it is essential to allow loss without a successful display at any subterm of any reduct of the lost term.

## Eighth test. Where the first failure occurs

Use any pair L₀ ⊆ U₀ satisfying the two bound equations of [C033](../research/claims/C033.md). Call members lower and upper. To handle an assignment means that every reduct has a further R-typed reduct with assignment reducing from the given one. Upper means legal in ordinary typing and handling after every permitted map to an R-valid future and every finite legal **lower** argument list. Lower uses upper lists instead. The chosen products along these lists are ordinarily sorted and convertible to the current type. A permitted map is a variable renaming preserving ordinary and R judgments. Handling is invariant under conversion of the subject and assignment. Membership is likewise invariant when legality is maintained. A lower head on an upper argument gives a lower result and an upper head on a lower argument gives an upper result, by appending the rest of the list. In our tables all ordinary assignments have sorts.

Every leaf is upper by the [normal derivation lemma](2026-12-15-identity-self-loop.md#exact-normal-derivations). Indeed the listed R introductions, formation proofs and variable applications use exact normal judgments throughout. This includes projections, their type leaves and the sorts. In particular the new J atom is upper. At a sort, upper implies lower, since the empty test is the only possible one.

Assume failure. Choose a smallest tree outside U₀ at its indicated assignment. Such a tree exists by the seventh test. It is

    Node(c,v,f,a)

with **all proper subtrees upper**. Convert the assignments of its immediate subtrees to the required parameter types. The following hold.

1. The first child c is even lower. The domain C = c e handles q in every future. The product F = Πy:C.v y e handles s in every future.
2. Every partial application J, J c, J c v, J c v f and J c v f e is upper. Only the final a loses this property.
3. Both f and a are upper but not lower. The return v a e may be dependent. No conclusion that v must be lower is used.

For 1, in any test of c the first argument, if present, has type convertible to e. Hence if upper it is lower. There can be no second argument since q is a sort. Thus upper membership of c suffices for lower. The sort e itself is lower, so c e handles q. Given a reduct of F in a future, first repair the domain at q, giving a further reduct C′. Extend that context by y:C′. The variable y is lower there even at C by conversion. The weakened v is upper, so v y e handles r. Apply this to the requested codomain reduct and form the product at s. This is the proof for an arbitrary dependent v.

For 2 use this elementary introduction argument, spelling out where upper membership enters. If the annotation handles its domain sort in all futures, take a further sorted domain after any request under a lambda. In the resulting extension use the lower variable. If the body handles the displayed codomain there and the codomain handles its own required sort there, introduce at a further sorted reduct of the recovered body assignment. Indeed that assignment reduced from the displayed codomain, so one may request exactly it. For a nonempty lower list use the first argument in place of the variable. If that instance of the body is upper at the instantiated codomain, the rest of the test follows by head contraction. All these uses allow passage to the chosen product by ordinary conversion and product injectivity, as in [C014](../research/claims/C014.md#a-criterion-with-no-rank-assumption).

Apply this argument first at λa:C.f a, for any upper c,v,f in the indicated scopes. Part 1 sorts the domain cofinally. With a lower argument, f a is upper and v a e handles r, including at the fresh lower variable. Thus the lambda is upper at F. Adding the unused d:e preserves this, by part 1 for F. This proves the assertions at both J c v f e and J c v f by conversion. Abstract f next, using part 1 for its domain and the same result at any lower f. Its codomain e → F handles its sort by formation, repairing F as before. The resulting lambda is the contractum of J c v. For the preceding step the domain of v is Πy:C.e → r, which handles its sort by the same argument using the literal r and its axiom. The codomain after binding v is Πf:F.e → F. It handles its sort for every lower v, including the fresh variable, by part 1 twice under the necessary weakenings. This proves the assertion at J c. At J itself use its leaf proof.

For 3, if a were lower then f a would be upper. If f were lower then f a would even be lower. Both contradict the choice of node since its term reduces to f a. In fact **all five partial applications in 2**, including J itself, are outside the lower class. Starting from any lower one, apply the remaining upper children and the lower dummy as appropriate. This would make the complete node lower. In particular this is a first failure between two actual upper operands in the empty context, though testing its nonmembership may require a further context and lower arguments. Conversely any such failure implies failure of historical EP by ordinary subject reduction and the definition of handling.

In a future witnessing the failure, the two heads f and J c v f e have [edges](../research/claims/C033.md#3-when-a-single-argument-matters) to the very same transported a. Indeed each passes every lower list, while adding this one argument triple at C enables the failed list by prefixing a to it. The assignments of the two heads can both be taken to be F by ordinary conversion.

### Fixed domain or smaller subtrees?

One can also force a failure with **no further argument** and domain H₀ = ΠX:e.X → X. This uses the [fixed loop theorem](2026-12-15-identity-self-loop.md#third-test-requiring-just-the-empty-context), giving a closed upper g:H₀ → e whose application to i = λX:e.λz:X.z fails to handle e. Use the seventh test to compile the four closed terms

    λd:e.H₀       λy:H₀.λd:e.e       g       i .

These are upper, the first two and the last by exact normal proofs, hence their compilations are upper by conversion. The resulting node uses the rule (e,e,e) and fails already at e. By [the fourth test of the loop proof](2026-12-15-identity-self-loop.md#fourth-test-a-permanent-loss-with-finitely-described-upper-witnesses), g can be chosen with a reduct of g i having no R-typable reduct at all. The compiled node reduces to g i and thus has that same stronger failure. The construction does **not** show all proper subtrees upper inside the four compiled children. The smallest-tree proof gives the latter property, but allows a longer lower test. Neither assertion presupposes the other.

## Outcome

Historical EP is **open**. The finite stock eliminates arbitrary syntax at the leaves of the joint application test. It also supplies explicit ordinary domain and dependent return witnesses at every application. In the smallest loss all proper subtrees are upper, and the last prefix still passes every lower list after arbitrary permitted changes of context. The missing step is to pass the final actual upper argument as well, including any further lower arguments at its dependent return. The stock alone does not make this a finite test. Tree depth and reduction length remain unbounded. The printed rule has its separate negative answer.

Two independent readings reviewed the representation and the argument tests respectively. The former eliminated an extra template using the third domain atom of K and counted the auxiliary stock. The latter identified the gap at every prefix and the shared edge, and pointed out the stronger fixed-domain conclusion. These are informal results. No kernel check of the representation or the new failure criterion is claimed.
