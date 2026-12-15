# Which computations need the argument?

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7746849767) · [Problem](../research/problem.md)

**Historical EP remains open.** The [application theorem](#fourth-test-an-application-with-no-unbounded-argument-condition) works in every PTS and leads to a [sufficient condition on occurrences of enclosing lambda variables](#fifth-test-the-bound-variable-plays-two-different-roles). The variable of an abstraction can occur in the assignment of its own body without restriction. [Keeping the literal subject](#sixth-test-keep-the-literal-subject) needs the condition only within the assignment sortings. There is a sharp limit. One [fixed closed projection](#eighth-test-one-fixed-projection-at-level-two) passes level one. Level two already tests universal historical EP in Ω⁺ and separately EP in ★.

## Route before investigation

Check the last [computed operator](2026-12-15-testing-a-computed-operator.md#eighth-test-the-probes-themselves-can-pass-at-every-level) with hereditary demands on product fields. Test how much a finite allowance can hide. Then switch the endpoint question from comparison of two types at every position to actual existence of R assignments cofinally along the subject. Use [the application test](../research/claims/C014.md) and [alternating classes](../research/claims/C033.md). In particular, can one give a head contraction the cost of checking the supplied argument while still paying for actual requests to sort an assignment under a binder? Compare [cofinal families](2026-12-14-cofinal-families.md), [parallel bounds](2026-12-15-bounds-under-substitution.md) and [C089](../research/claims/C089.md) in their unrestricted scopes. Seek a proof or an independently verifiable obstruction. Pivot after at most eight unsuccessful attempts.

## First test. Require all the fields

Use ★ and e:e. Start with [Eₙ and Cₙ](2026-12-15-testing-a-computed-operator.md#second-test-a-family-of-checks-on-ordinary-terms-in-a-fixed-context), including [the additional clause](2026-12-15-testing-a-computed-operator.md#fourth-test-what-about-a-redex-created-during-head-evaluation) on the first n steps. A bad head step takes an identity I(Y) at a lambda whose written domain begins with two products, where Y has an infinite [marked path](2026-12-15-typing-a-contraction-before-using-it.md#third-test-every-order-must-use-a-new-identity), denoted by HasW. Each restart in this path takes place in the annotation of a marked identity on the way to a product.

Strengthen Cₙ(m,A) as follows, also in every use of C in E. When weak-head evaluation in k ≤ n contractions ends at a value, put h = n−k and require the following in the actual scope. Use the same convention on all target extensions.

* At a product Πx:D.B require Cₕ(D,e) and Cₕ(B,e) under the fresh declaration x:D in the second check. For j < h and Cⱼ(a,D) also require Cⱼ(B[a/x],e).
* At a lambda λx:T.b require Cₕ(T,e). The earlier clauses cover the body at every j < h on the fresh variable by reflexivity.
* At a variable head require Cₕ for each operand at **some** ordinary assignment of that operand. There are no conditions on the assignment chosen from the rest of the list.
* At a sort nothing is required.

Use the notation E,C for the resulting checks. At fixed n define E first, using comparisons and term checks only at smaller indices. For the C clauses recursing at unchanged index, k must be zero and every new subject is structurally smaller. Thus lexicographic recursion on the index and subject size suffices even when the chosen assignment is larger. The extension, transitivity and transfer arguments apply as before. For downward closure at a new clause use induction on this same pair. In particular the extra checks are independent of a change of assignment of m.

The [typing theorem](2026-12-15-testing-a-computed-operator.md#third-test-a-computed-operator-under-a-dependent-application) still holds under its hypothesis on conversions with these new tests. For product formation check the two premises at the given level with the lifted substitution for the second, and the second also at smaller levels extended by the supplied arguments. Use domain formation at a lambda. At a terminating application f a, if the last operand is consumed, the proof uses the C check on the substituted body at j = n−l−1 where l steps exposed the operator lambda. Subtracting the number of steps remaining to the value leaves exactly h for all its fields. If a is not consumed, the result is a variable spine. Its old operands pass at h from the function check and the new one from the argument check by downward closure. These are the only additional cases in the induction.

## Second test. What passes at every index?

Call m qualified if for every n there exists an ordinary assignment A with Cₙ(m,A). Say qualified **at A** when a single A works for all n. The following conclusions apply to ordinary terms in any ordinary context.

1. At any terminating head computation of a qualified term every immediate field of the result is qualified, with fresh binders retained.
2. Supplying a qualified argument to an exposed product in its codomain also gives a qualified result, when the qualification of the argument uses the exposed domain.
3. No finite sequence of these selections leads to an expression admitting HasW. Use maximal eligible marks **afresh** at any point.

For a product and for a lambda domain use arbitrarily large n in the first test. At a lambda body use a fresh variable at the actual domain, which passes at all levels. At a product with an argument use the last clause for its codomain. Only a product field and a lambda domain have the same specified assignment e in this reasoning. The assignment of m may vary with n, so the returned assignment at a lambda can vary too. At a variable spine, for a desired level h, take the check with n equal to h plus the finite length of the head computation. It supplies the required existential assignment separately at each operand. This proves 1 and 2. A term with HasW has a bad contraction at a finite position on its head path. That contradicts qualification regardless of assignments. Iterate 1 and 2 to conclude 3.

In particular two convertible qualified expressions agree on every test obtained from E by supplying only arguments qualified at the corresponding domains at all indices on both sides. Indeed every terminal word answer is negative even with marks reset at the chosen fields. The same holds with qualification at just one side's domain provided the other product's actual return is also qualified. This accounts for the direction of transfer one would still have to establish for arbitrary actual probes.

### The control with one contraction

The last supplied r₀ of [the eighth test](2026-12-15-testing-a-computed-operator.md#eighth-test-the-probes-themselves-can-pass-at-every-level) no longer passes at all indices at H → e. Indeed R of that test (the right operator, not the typing relation) has type H without conversions. Thus it qualifies there. Supplying it to the lambda r₀ produces the product

    Πt:R Y Q.e .

The first d selects R Y Q and the second selects Q I(Y). The latter has HasW, contradicting 3. More explicitly, for any high enough index the demand on the returned product at e reaches through these fields, with enough contractions left for the bad step. We used the unchanging assignment H → e for this supply, so the application clause can be used at every prescribed smaller index.

At index zero, however, r₀ is a lambda whose new condition just tests H at e. That holds by the common rules. No argument needs checking in the body. Thus the old contradiction at index three of the *closed normal term at its R type* persists, using the level-zero probe. Even a long finite check of the last argument can be defeated by replacing r₀ by a chain of more than that many identity delays at H → e. These steps use identities with domain H → e, which has e as its codomain, and do not reach a value within the allowance. The two d selections in E still use the eventual product. This control is conditional throughout on the existence of a sorted Y with HasW.

Consequently agreement with actual probes qualified at every level is much easier to obtain from formation premises than agreement with the bounded probes the proof permits. The latter discrepancy is specific to the observation used so far. We now ask about R typing directly.

## Third test. Charge the contraction in a request for an R typing

From now on work in an **arbitrary** PTS. Ordinary typing is D and reduction-only typing is R. Write ↠ for arbitrary finite compatible beta reduction. A request on m is a reduct v of m. At type T a reply means

    v ↠ w       T ↠ U       Γ ⊢R w:U .

We use the following version of a standard reduction sequence. Define m ⇒ₙ v by a finite tree.

1. Take k ≤ n weak-head contractions on m. A prefix of the head computation is permitted, including zero steps even at a redex.
2. Keep the resulting outer constructor and perform ⇒ₙ₋ₖ independently on its immediate fields, retaining any binders. At a leaf keep it.

The index counts the maximum number of head contractions on a branch, including those inside annotations. It does not count field selections. It is distinct from the [number of parallel rounds](2026-12-15-bounds-under-substitution.md). At zero the only request is the subject itself. Every such tree gives a compatible reduction and increasing the index is allowed.

### Coverage

The union over the indices is ordinary compatible reduction. Here are details, to specify exactly what is being charged at an application. Drop the bound and call the resulting relation S. Every finite tree can be bounded by summing the head lengths along each branch and taking the maximum. S is reflexive and can be prefixed by weak-head steps, by concatenating the paths at the root.

S is preserved by simultaneous substitution of S-related terms on the two sides. Use induction on the tree. Each original head contraction copies identically under the initial substitution, including when new redexes appear in arguments. At a variable leaf use the given S path of its replacement. At each other constructor use the component inductions. Lift through a binder by the fresh variable and weakening. The needed renaming property follows by the same tree induction with variable replacements.

If m S v and v takes one compatible step to w, then m S w. For a step within a field use induction on the tree of m S v at that field. For a root step the final constructor was an application. After the initial prefix the term was f a. Its function subtree reaches λx:D.b, so f takes head steps to λx:T.c with c S b. Its argument subtree gives a S a′ where v = (λx:D.b) a′. Follow those function steps, supply a, and use c[a/x] S b[a′/x] by simultaneous substitution. This proves the assertion. Iterate starting at reflexivity. In particular coverage is of the requested **exact** reduct, with no assumption that internal reductions preceded the head steps.

## Fourth test. An application with no unbounded argument condition

Write Hₙ(Γ,m,T) when every ⇒ₙ request on m has a reply at T. No bound is placed on the reply. This property is downward closed in n and unchanged by conversion of T. For the latter join the actual assigned U and the new target and reduce the assignment only. Let H mean that all Hₙ hold. This is exactly handling in [C014](../research/claims/C014.md).

For an R-valid Γ and ordinary Γ ⊢D m:T define Kₙ(m,T) recursively, requiring both of the following in Γ and in **every R-valid extension** by finitely many new declarations.

1. Hₙ holds at the weakened term and assignment.
2. If m takes k steps to a first head lambda λx:L.b, choose **any** ordinarily sorted Πx:D.B convertible to T. At every j with k+1+j ≤ n and every ordinary argument a:D satisfying Kⱼ(a,D), require Kⱼ(b[a/x],B[a/x]).

The smaller K checks start in the actual target extension. In particular all further extensions there are included. Ordinary typing of the required contractum follows by ordinary conversion, application and subject reduction. This definition makes sense at types T without their own sort. If a product can be chosen, the definition still uses its ordinary sorting. The negative occurrence at an argument is at a strictly smaller index.

K is downward closed in the index, stable under R-valid extension and invariant under changing the assignment by conversion **when the new ordinary typing is available**. These properties follow from the quantifiers and H. A variable with its declaration passes at every index, by lookup and absence of head steps. More generally K₀ just asks for one reply in each extension. One in the original context suffices by R weakening. These observations apply also when an axiom target has no axiom of its own.

**Application theorem.** Suppose Γ is R-valid and we have an ordinary application with f:Πx:D.B and a:D. Then for every n,

    Kₙ(f,Πx:D.B)   and   Kₙ(a,D)    imply    Kₙ(f a,B[a/x]) .

Work throughout in any R-valid extension. The product is ordinarily sorted by correctness of the function typing. At a request whose prefix does not consume the displayed argument a, the request has the form f′ a′ with f ⇒ₙ f′ and a ⇒ₙ a′. Indeed all prefix steps were in the function and may be prefixed to its subtree. Use both H replies. The first assigned type is a reduct of Πx:D.B, hence a product Πx:D′.B′. The second assigned type reduces from D. Join the two domains by confluence and change just the assigned types in R. Apply to the replied argument a″. Its result B′[a″/x] is a reduct of B[a/x], since a ↠ a″. There is no sorting requirement on that output of application.

If the prefix consumes a, then f reached λx:L.b in k steps. The remaining request starts at b[a/x] with allowance j = n−k−1. Apply clause 2 at that j using downward closure on the argument. The H part gives the reply. Finally, to verify clause 2 for f a, a path of length h to a lambda necessarily consumes a this way. It reaches the new lambda from b[a/x] in h−k−1 steps. Invoke clause 2 of Kⱼ for that contractum with the proposed next product. Its available indices i satisfy exactly h+1+i ≤ n. This proves both requirements.

In contrast with the mark comparison, **arbitrary type conversion** here causes no extra obligation. In particular the product chosen by the next application need only be convertible to the actual dependent return.

## Fifth test. The bound variable plays two different roles

The application theorem gives a sufficient condition in **every** PTS, allowing unbounded reductions both in the subject and in comparisons. The point is that while checking the *assignment* of a lambda body we can always put the lambda's own variable in a better class than an argument. This works even if the body and its type both mention that variable.

Use ordinary proof trees presented as follows. Contexts are D-valid, lookup uses any declaration, and axioms work in any such context. Use the usual product and application rules. Show the three premises at an abstraction explicitly,

    Γ ⊢D A:p      Γ,x:A ⊢D b:B      Γ,x:A ⊢D B:q        Ru(p,q,s).

Such a presentation follows from ordinary generation at the product and a weakening-admissible version of the rules. Conversely it gives ordinary derivations. At conversion only the proof being converted is traversed. Require the ordinary typing of the target and the ordinary conversion as in D, with no further test on that ordinary evidence. Likewise do not traverse context formation when checking lookup. All other indicated typing premises are traversed. Give binders distinct names.

### The condition

In the traversed tree of a proof, at each lambda as above require

> No variable bound by a strictly enclosing lambda of this tree is free in B.

An enclosing lambda binds in its body and in the formation proof of its body assignment, not in its own domain. A product binder does **not** count. Variables in the starting context are also unrestricted. This is a condition on a chosen ordinary proof. One can change B by ordinary conversion if one has the sort and the rule for the new choice. The condition is on the expression B itself. It does not recursively ban indirect dependencies through the declarations of the variables occurring in B. In particular x can occur in B even if its domain A depends on all the older binders.

**Theorem.** Given such a proof of m:T, in an R-valid context supply every variable by an ordinary term at its specialized declaration, with Kₙ at that declaration for every n. Then for every n the instance of m passes Kₙ at the instance of T. Hence every compatible reduction of the instance has a reply. The map need not take variables to normal terms or keep any free variable fixed.

### Proof

At a subtree let S be the initial variables and the variables bound by enclosing products, and L the variables bound by enclosing lambdas. Induct on the proof with the following hypothesis on the map, for **any** n.

* For S require all indices at the specialized declarations.
* For L require index n **only for names free in the current subject**.
* For all variables, including the other names in L, require ordinary typing at the specialized declarations.

One detail of this statement will matter at the formation premise of a lambda. There the newest x belongs to L and the premise can be used at any index because we supply a variable that passes at every index. We do not change which earlier names count as enclosing lambda binders.

Ordinary substitution gives all the ordinary judgments. Lookup, axioms, application and conversion follow immediately from test four. The free names needed by each visited operand or domain are present in the corresponding parent expression. In the other cases we can start after any R-valid extension of the target, because ordinary typing and all the K assumptions persist there.

For a product, a request is a pair of component requests at n. Ask for the domain. Its reply X has exactly the required R sort, since a sort does not reduce. Extend by x:X. The new variable has ordinary type the specialized original domain by conversion, and passes there at every level by lookup and assignment invariance. This meets the requirement on the new name in S. Obtain the codomain reply under that declaration and form the product with the original rule. There are no head lambda tests on a product.

For a lambda there are **two** cases to check.

1. If supplied with a Kⱼ argument as in clause 2, its head cost is zero and j < n. By product injectivity and ordinary conversion that argument satisfies Kⱼ at the actual domain A after specialization. Use it for x in the body induction at j, lowering the old bounds to j. The requested return is convertible to the body assignment at the same actual argument, and ordinary typing there follows by the chosen application and subject reduction. Transfer Kⱼ. No use of the formation proof of B is needed here.
2. If retaining the lambda in Hₙ, a request is again on its two components. Obtain X for the domain and extend by x:X as at a product. In this extension the body reply yields a further reduct b′ of the requested body with R assignment V, where B after specialization reduces to V. We now have to sort V or a further reduct. The needed request can cost **arbitrarily more than n**.

   By coverage choose any finite l giving that request on the instance of B. In the proof of B:q, the only possible free name from L enlarged by x is x, by the condition. Its supplied variable passes for every l. All S images still pass at every level. Use the induction hypothesis for this premise **at l**. It gives V ↠ W with W:q in R. By assignment reduction b′:W in R. The original product rule forms Πx:X.W and gives the required abstraction. Its assignment reduces from the requested original assignment after specialization.

These inductions are on the finite ordinary proof, with no descent requirement on l. Both cases hold in every allowed extension. This proves the theorem.

The reason for excluding only the strictly older lambda variables is now explicit. During a head application they may have been supplied with arguments certified just at a smaller index. At the new assignment request we have no way to increase those earlier indices from the K hypotheses. In contrast any intervening product binder was *always* handled by a fresh variable. This is where the test differs from putting a uniform bound on the number of parallel reductions made in an application.

## Sixth test. Keep the literal subject

To recover the same subject, we need the condition in test five on fewer paths. Traverse the proof of m:T as before, except at each lambda. Follow its domain and body as usual. Set aside the premise B:q for the body assignment and apply **test five to that subtree with a fresh start**. That is, count strictly enclosing lambdas only inside this subtree. There is no restriction on uses in B of the enclosing variables of the main proof, including its lambda variables. Each subtree set aside must pass. Continue to disregard ordinary evidence for conversion targets and context validity.

**Claim.** Take such an ordinary proof and an ordinary typed substitution into an R-valid context. Require R typings of its actual images at some assignments convertible to their specialized declarations. Additionally, for each original variable looked up in the traversal by test five of **any** of the subtrees set aside, require its image to have Kₙ for every n at its specialized declaration. Then

    Γ ⊢D m:T     implies     Δ ⊢R mσ:V     for some Tσ ↠ V .

This is about precisely mσ, including any redexes it contains. The extra condition includes lookups used in deeper formations in the traversed subtrees, which need not be free in the subject of the topmost sorting. It suffices for each such actual to have its own proof passing test five in the target context at a convertible assignment. Apply that theorem with the identity and transfer at the ordinarily available specialized declaration.

For the proof, test five requires all levels for initial variables only when looked up in its traversed proof. This slight refinement follows by discarding the unused assumptions on initial variables in the induction. Ordinary typing for all the variables is retained. Now induct on the main traversal. At lookup join the assigned type with the specialized declaration by confluence. At conversion do the same with the new target. Axioms and products are direct, with exact sorts recovered at product formation. At application the two assigned types can again be brought to a common domain by reduction. The return is a reduct of the original return at the identical argument. Under any binder, extend with the **literal specialized domain** since formation was recovered exactly. Earlier actuals weaken and the fresh variable has all levels and its exact R typing.

In the lambda case the body induction gives R at some V below Bσ. Ask test five on the subtree B:q for this particular reduct V. Any names bound along the main traversal are supplied by fresh variables there, and all originally supplied names needed by that theorem have its required qualifications. We get V ↠ W with W:q in R. Change the body assignment to W and abstract with the original rule. This proves the claim.

### Historical conclusion

Use the identity substitution. Establish R validity by the same claim in order on proofs of the declaration sortings. For a type T that is not a literal sort, also take a proof of its ordinary sorting satisfying the test with fresh start on each set-aside subtree. This gives T its required exact R sort. A literal sort needs no such premise since it has no proper reduct. Thus the historical conclusion follows on these proofs in **every** pure type system. Choices of proof for context, subject and assignment can be different. There is no normalization hypothesis on the terms or the comparisons.

In particular, in the [normal supply problem](../research/claims/C089.md) take any indicated proof for E:e with passing subtrees. It suffices to give passing proofs as in test five for just the actuals looked up in the indicated subtrees. The conclusion is then **E(σ):e in R**. The other actuals need only their original R typings and ordinary typings at the specialized declarations. The earlier closed parameters and an arbitrarily long local suffix are allowed. Variables left in place at convertible R-sorted declarations automatically satisfy the additional requirement by lookup and ordinary conversion.

In the [Five and Seven tests](../research/claims/C089.md) the proof at the very end can hide a difficult assignment. For example, if λd:e.g e uses a separately derived sorting of B under d, merely seeing g e as the entire body gives no control on the lambdas in the proof of B. Also the particular supplied value needed for an original name in that proof may itself demand the full test five. Neither implication can be inferred just from the five nodes.

## Seventh test. A case that cannot be assigned the earlier numbers

Use ★. Compare the [numbered proof system J](2026-12-15-retaining-the-assignments-of-lambda-bodies.md#sixth-test-charge-the-supplying-application-instead). There, for each contraction of a lambda with number k the application must have a number at least k. At such a lambda introduced at level n the bound variable is available at n−k. Entering an application operand costs its number, and proving the assignment of a lambda body as a subject costs one.

Put

    M = e → e                      G = Πz:e.(z → e) → e
    j = λv:e.v                     d = λz:e.λu:(z → e).z
    b = λg:G.λh:M.λx:e.h (g x (λu:x.e))
    p = λc:(G → M → M).c d (c d j) e
    S = p b .

All four definitions j,d,b,p are normal. Their respective assignments are M, G, G → M → M and (G → M → M) → e. They have proofs using just the common rules. In particular g x takes exactly λu:x.e, whose own body has assignment e. The only nonconstant result needed at a lambda in d is (z → e) → e at z itself. Thus the proofs satisfy test five. S reduces to e, since b d h returns the function sending x to h x after contraction in the argument. Every request on S has a reply at e by test five.

**There is no decoration of S typable in J that compares with e** by the numbered conversion. As in the earlier [normal-supply comparison](2026-12-15-retaining-the-assignments-of-lambda-bodies.md#seventh-test-a-conflict-forced-by-one-supplied-expression), this includes all choices of decorated assignments and comparison paths. Here are the details.

1. Each d in p has an outer lambda number at least one. Invert the J typing there. The assigned type of the body λu:(z → e).z must be numbered-convertible to a product with written domain z → e, by inversion at the inner lambda. Its subject in the outer assignment formation must have z free, by confluence and preservation of this occurrence in every reduct of that domain. A J proof visits the free occurrence at or below the level of this formation. Since the level has already dropped by one, availability of z forces the asserted bound. This reasoning does not require that the chosen assignment itself be a product.
2. Write k for the lambda number at x in b, i for the application of h, and l for the application of g to x. The occurrence of x in that application enters two operands, so k ≥ i+l. It already has this constraint before any substitutions.
3. Numbered comparison with e requires permitted reduction to e by confluence. The initial redex p b must contract. In the result the first b receives the first d and h = b d j with the second d. To reach e the outer copy's application of h must consume the x-lambda of the inner b. Hence i ≥ k. The two copies come from the **same** decorated operand b. Precomputing the inner operator b d j before supplying it still leaves its outer x-lambda, since no step under that lambda can remove it.
4. The application of g to x must contract in the outer copy too. Its only possible operator is the first d. Indeed the inner h is j, the inner g receives the second d, and j and both d's return their relevant input unchanged after full application. More explicitly, in either copy the spine g x (λu:x.e) can return its x by the two d steps only. In the inner copy that returned x is the actual operand received from the outer one. Reducing either of these spines under its binders first still uses the contraction applying that copy's d to x. There is no other source of the final e in head position. Thus l ≥ 1.

The three inequalities contradict each other. Tests five and six admit all the ordinary conversions here. For instance take normal declarations

    a:(G → M → M) → e,   c:G → M → M,   f:ΠX:e.X → e,   y:a c
    E = f (a c) y .

Supply p,b and retain f, y with y's declaration changed to e. The normal source E:e and the image f S y satisfy test six and give the exact R sorting. The latter has no J typing in a decoration of this target. The declarations for f and y have no lambda or application numbers at all, so inversion would require a decorated S typable and comparing with e. The obstruction is to J here. In R one could also reduce the assigned domain of f S from S to e directly.

## Eighth test. One fixed projection at level two

Here is a limit to the positive theorem. Take Ω⁺ of [C088](../research/claims/C088.md) with its fresh sort e, or separately ★ with its sole sort e. Both have e:e and (e,e,e). Put

    P = λX:e.λy:X.λd:e.y
    T = ΠX:e.X → e → X .

**Theorem.** In the empty context P passes K₁ at T. Asking whether P passes K₂ at T is equivalent to historical EP for **all** pure type systems in the Ω⁺ test, and to historical EP in ★ in the other test. This holds also with K₂ replaced by Kₙ for any prescribed n ≥ 2. In particular the level-two assertion is **open**.

P is closed and normal and has the exact type T by the common rules. The last assignment X uses a strictly older lambda variable. This dependence is forced. In Γ,X:e,y:X,d:e the assignment of y is convertible to X, so must reduce to X and therefore contain it free. The guard of test five really fails here, even though the guard of test six for the closed judgment itself poses no problem.

### All requests through level one

The initial subject is normal. Given a first actual U:e passing K₀, obtain U ↠ V with V:e in R. The returned lambda

    λy:U.λd:e.y   :   U → e → U

passes K₀, by reducing U to V and using the common rules at V. In fact if U passes Kⱼ at e then the Hⱼ part of this return always holds. The only nontrivial subject request is in U. Ask for that very request and use its R-sorted response as V. This works in every R-valid extension. For arbitrary convertible choices of the first product the argument can be transferred to e and the returned check back to the instantiated codomain, by ordinary typing and product injectivity. This proves K₁.

At K₂ the new check is exactly this one, in an arbitrary R-valid context:

    U:e passes K₁      v:U passes K₀
    ⇒  λd:e.v passes K₀ at e → U .

Indeed the H₁ part after the first input was just handled. Now the second head lambda takes no steps to expose. Any choice of a convertible second product can be treated by transfer at its domain and after instantiation. Conversely use the two written products. Context extensions between the inputs are covered by the same quantification, since the first qualification persists under extension.

If U passes K at **every** index the displayed implication follows. Use the K₀ reply on v, with assignment V below U. Ask H on U for this V, sort a reduct at e and introduce the lambda at that choice. The next argument shows why one cannot just replace K₁ by all indices for this inference.

### From the normal supply test

Use the first test of [C089](../research/claims/C089.md). Take any normal R-valid telescope Z, normal Z ⊢R E:e, and normal actuals σ in any R-valid Γ with R assignments convertible to the corresponding specialized declarations. Add a fresh

    g : ΠZ.E .

The type is closed and has R sort e by the mixed rules. For any positive integer t take the following probes in this extension, with unused w binders.

    U = (λw₁:e.…λwₜ:e.λZ.E) e … e σ
    v = g σ .

Here there are t copies of e in the argument list, followed by the actuals in order. Use identical weakened actuals in the two probes, without requiring that an actual be exactly typed at its expected declaration. The conventions cover empty Z. Then

* U:e in R, U ↠ E(σ), and U passes Kₜ at e.
* v is normal with no lambda head. It has R assignment E(σ) and passes K at U at **all** indices.

For the typings use the common rules to form the iterated abstraction ending in E and to type it at the corresponding telescope ending in e. Each dummy application consumes e exactly. At every actual take a join of the assigned domain and the operand's R assignment, leaving the assigned codomain untouched. This gives the two stated assignments as in [C088 §1](../research/claims/C088.md#1-a-normal-call). Convert v to U in D. Since v is normal with variable head, its R assignment is already below U and suffices in every extension at every index.

Every ⇒ₜ request on U removes at most t initial dummy applications and does nothing else. Indeed the lambda telescope including E, and all arguments, are normal. As long as a dummy is left there is only its application to e to contract. Each such contraction leaves the same form with one less dummy. If a request keeps an application and continues into the operator to make further steps, these still lie on the same branch of its tree. The right subtrees have normal operands. Thus consuming even the first σ argument would cost at least t+1 on one branch. Each remaining term has R sort e by the very same typing argument. A lambda head of U is impossible by ordinary subject reduction since a product cannot be convertible to e. This proves Kₜ including extension stability.

Now apply the level-two implication with these probes. The resulting λd:e.g σ is normal, so the K₀ answer is an R typing of the literal lambda. Invert abstraction. There is a sorted assignment for g σ in the extension by d:e. By variable-spine inversion it is a reduct of the weakened E(σ). In detail each application must use a product assignment reducing from the remaining telescope, so projection of its second field followed by substitution of the unchanged actual gives the same assertion for the next result. Final assignment reductions preserve the assertion. Remove d and g from the sorting by strengthening along the reduction. We obtain precisely some R-sorted reduct of E(σ) in Γ. Neither the original context nor its local suffix has any bound. C089 now implies the stated historical property.

Conversely EP in the tested specification gives Kₙ on every ordinary typing by induction on n. Use ordinary subject reduction and EP at each requested subject, dropping the last expansion if present, to get Hₙ. At clause 2 apply ordinary typing and subject reduction to the actual contractum and use induction. Universal EP includes the Ω⁺ test by the fixed-system equivalences of [C089](../formal/FrontierResearch/NormalTelescopeSubstitution.lean). Downward closure gives the equivalence for each later level as well.

Thus **any fixed finite number** of additional levels demanded of the first probe, and even all levels of the second, still allow witnesses to failure if EP fails. The first probe can depend on the number. This says nothing about a single first probe that passes every level.

## Kernel check of the extraction in test eight

The input below uses the repository's [normal supply predicate](../formal/FrontierResearch/NormalTelescopeBlocks.lean) and [variable-spine theorem](../formal/FrontierResearch/NormalTelescopeSupply.lean). `Pick` asks for just some R typing of the literal result after the two probes. The code checks this **in arbitrary target contexts** and establishes both equivalences by [C089](../formal/FrontierResearch/NormalTelescopeSubstitution.lean). The first direction adapts the [closed extraction](../formal/FrontierResearch/NormalTelescopeSpecialization.lean), removing two fresh variables. For the converse the chosen sort of a reduct may be different from e. The mixed rule (e,s,e) suffices. The argument above relating these literal results to K₂, and the earlier proof by finite trees, are informal.

Lean 4.33.1 accepted this via `lake env lean --stdin` in `formal/`. Both reports list exactly `propext`, `Classical.choice` and `Quot.sound`.

```lean
import FrontierResearch.NormalTelescopeSubstitution
namespace FrontierResearch.Project
open Tm Regular NormalTelescope
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open HeadCall (CanType)
universe u
variable {S : Type u} {P : Spec S} {e : S}

def Pick (P : Spec S) (e : S) :=
  ∀ {Z Γ E σ}, Tel P Z → R P Z E (sort e) → NF E → Supply P Z Γ σ →
    CanType P (prod Z E :: Γ) (wrap e (feed Z (fun i => sh (σ i)) (var 0)))

theorem recover (r : Rules P e) : Pick P e ↔ Specializes P e := by
  constructor
  · intro test Z Γ E σ z w ne d
    have p := closeProd r z w
    have a := anywhere p d.valid
    obtain ⟨_, u⟩ := test z w ne d
    obtain ⟨_, _, _, y, g⟩ := Repair.generation u
    obtain ⟨_, b⟩ := codomain g
    have q : Lookup (sort e :: prod Z E :: Γ) 1 (prod Z E) := by
      have eq : sh (sh (prod Z E)) = prod Z E := by
        unfold sh
        rw [closedRen p, closedRen p]
      have l : Lookup (sort e :: prod Z E :: Γ) 1 (sh (sh (prod Z E))) := .succ .zero
      rwa [eq] at l
    unfold sh at y
    rw [feedRen] at y
    have t := principalClosed p q y
    change Red (E.sub (fun i => sh (sh (σ i)))) _ at t
    have eq : E.sub (fun i => sh (sh (σ i))) = sh (sh (E.sub σ)) := by
      unfold sh
      rw [ren_sub, ren_sub]
    rw [eq] at t
    obtain ⟨_, u', srt⟩ := strip (d.valid.extend a) t b
    obtain ⟨_, v', out⟩ := strip d.valid u' srt
    exact ⟨_, _, v', out⟩
  · intro spec Z Γ E σ z w ne d
    have p := closeProd r z w
    have a := anywhere p d.valid
    have j := Has.start a
    rw [closedRen p] at j
    have x := (d.up a).use p j
    unfold sh at x
    rw [← ren_sub] at x
    obtain ⟨_, _, red, typ⟩ := spec z w ne d
    have h := (d.valid.extend a).sorts r.ax
    have y := Has.wk (Has.reduce rfl x (red.ren Nat.succ)) h
    exact ⟨_, .abs y (.prod h (.wk (.wk typ a) h) (r.left _))⟩

theorem allSystems : (∀ (I : Type u) (H : Spec I), EP H) ↔ Pick system none :=
  universalSpecializes.trans (recover rules).symm

theorem oneSort : EP Delay.P ↔ Pick Delay.P () :=
  singleSpecializes.trans (recover starRules).symm
#print axioms allSystems
#print axioms oneSort
end FrontierResearch.Project
```

## Status and next question

Independent review checked the field test, request coverage, application, scope of the induction under a binder, exact conclusion, comparison with J, and the two directions and context quantifiers at the projection. The proofs are informal except for the kernel check of the final extraction. The first two tests concern the [marked path](2026-12-15-typing-a-contraction-before-using-it.md), which is sufficient for a particular comparison obstruction but has not been shown necessary for the [two-branch problem](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation). Neither is settled. The later tests on R avoid any hypothesis on these paths and retain [the original historical question](../research/problem.md) including the dependent-domain obligation. The [printed rule](../research/claims/C001.md) remains refuted.

At the fixed projection, the value substituted for X has a sort as its assignment, so it can never expose a lambda. Requiring H at every index of such a value creates no recursive test on further supplied arguments for that value. Can this stronger requirement be imposed exactly where needed in a derivation, and which actual applications then lose the proof of test four?
