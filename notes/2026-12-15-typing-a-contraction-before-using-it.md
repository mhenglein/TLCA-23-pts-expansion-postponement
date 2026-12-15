# Typing a contraction before using it

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7745817936) · [Problem](../research/problem.md)

**Historical EP and the two-branch test remain open.** For the fixed operator, a successful closed argument would force a [marked identity contraction in every reduction to a product](#third-test-every-order-must-use-a-new-identity). In a typed equality proof the first discrepancy [requires a reverse step](#sixth-test-the-first-disagreement-in-a-proof). The [endpoint lemma](#endpoint-lemma) rules out supplying a literal lambda and the identity together at a minimal discrepancy, even after a substitution satisfying three local checks.

## Route before investigation

Use the [fixed function](2026-12-15-a-certificate-for-the-shifted-arguments.md#seventh-test-one-fixed-function-for-which-a-first-product-would-suffice) with its [exact assignments](2026-12-15-which-argument-types-the-selector.md#seventh-test-why-postponing-the-assignment-can-work-forever). To consume the identity at an equality probe one must justify its type by exposing another product. Seek strict descent in the justification of equality itself. Check the published equivalence for typed equality in pure type systems. Verify exactly what can happen to proof size under head reduction, conversion of products, context change and substitution, especially when the actual arguments are supplied later. Test against the [open comparison control](2026-12-15-conversions-needed-by-the-probes.md#eighth-test-match-the-whole-receiver) and the [paired-binder limit](2026-12-14-head-test-limit.md). Keep the general [dependent supply](../research/claims/C089.md) as target. Pivot within eight unsuccessful attempts.

## First test. A typed equality premise

Use the judgmental presentation in [Siles and Herbelin, *Pure Type System conversion is always typable*, Figure 2 and Theorem 4.5](https://doi.org/10.1017/S0956796812000044) ([paper](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/0BFD4C10E4EBB7884E906982CD1B017F/S0956796812000044a.pdf/pure-type-system-conversion-is-always-typable.pdf)). Their equivalence applies without normalization or functionality. We need it only in ★. Write e for the sort. In this presentation conversion of a typing uses an equality judgment of the two types at a sort. Equality has symmetry, transitivity, structural rules and its own change of type. In particular the computation rule proving

    (λx:A.M) N = M[N/x] : B[N/x]

uses actual typings of N:A and of M:B under x:A, with the two formation inputs. We can take finite proofs in this system of any ordinary typing, and of equations between convertible ordinary terms of the same type. These assertions were checked against the article, including the direction from ordinary typing. They do not say that a specified common reduct occurs in the proof or that projection or substitution preserves its height.

Take a closed responsive operand at the [fixed function](2026-12-15-a-certificate-for-the-shifted-arguments.md#the-implication) if one exists. Use actual projections as fixed in the [selector proof](2026-12-15-which-argument-types-the-selector.md#are-these-the-projections-in-the-computation). Write Xᵢ for successive applications along the closed path from there. In the step to a product we encounter literally

    Q I(Xᵢ₊₁) ⇝ e → Πk:((Xᵢ₊₁ → B) → e).k (λh:Xᵢ₊₁.(I(Xᵢ₊₁) h) e)
    Q = λu:(Xᵢ₊₁ → e → B).e → Πk:((Xᵢ₊₁ → B) → e).k (λh:Xᵢ₊₁.(u h) e)
    I(X) = λv:X.v .

Indeed on the fresh probes the proof returns its final input and the actual continuation is Q. The argument to it and its own X use the same expression at the bound w, with the same substitutions. Proceed at this actual X, which in turn reaches a product by ordinary generation. Each Xᵢ is an application. It has ordinary sort e and the [two-branch property P](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation). Here P means that weak-head evaluation gives a product with codomain Πk:Z.k applied to a literal λh:X.h a or λh:X.(I(Y) h) a, and continues at X and also at Y in the second case to any finite depth. Retain all the binders.

Thus a typed **root beta equation** at the last displayed step has a proper premise

    I(Xᵢ₊₁) : Xᵢ₊₁ → e → B .

The same demand is present in the actual application proof at that product choice. It requires a conversion of Xᵢ₊₁ to a product in ordinary syntax. For a strict descent in the typed proof this observation by itself is insufficient, in two places.

* At the identity introduction one can give v a changed assignment before abstracting. After introduction there may also be several conversions of the assigned product, via assignments that are not products. Projecting into their second fields is then not a subproof operation.
* Even a typed equation Xᵢ₊₁ = e → B can pass through arbitrary expansions. The literal last redex on the **next** weak-head path need not occur anywhere in the derivation of that equality.

These issues differ from the earlier permission to supply an arbitrary ordinary substitution to an open step. Here we ask about the actual finite equality premises before instantiating them.

## Second test. Select the identity application while it is still open

Work on ordinary terms in ★ with free variables allowed. Mark **application nodes**. The mark is copied with the node, including when a binder is supplied. It disappears at contraction of that application, or on erasure of the whole subterm. The marks have no effect on ordinary typing or evaluation.

At a marked occurrence in its own scope require the following.

1. Its operand is a literal I(Y). Its operator is some b, so it reads b I(Y).
2. After every ordinary typed substitution into any ordinary context, every lambda reduct of the substituted b has a written domain starting with two products. In other words its first two domain binders have the form Πz:T.Πv:D.E. References to z are allowed in the inner product.

We require this of each occurrence, including in annotations. The conditions persist through ordinary substitution if the inserted terms satisfy them, by composition. They also persist through compatible reduction. Inside the operator use closure under substitution of a reduction. In I(Y) only Y can change. At copying or instantiation use ordinary substitution, with weakening under intervening binders. A reduction in an earlier declaration does not affect admissibility of an ordinary typed map since the declarations remain convertible. These arguments apply to all ordinary reducts in their new actual scopes.

Whenever a marked beta step is available, Y has an ordinary sorting and is **ready**, meaning weak-head evaluation reaches a product. Indeed I(Y) has ordinary type convertible to Y → Y by generation. Compare with the written domain of the operator. The second product forces the weakening of Y to convert to a product. A product reduct follows by confluence, dropping the unused binder by renaming, then use head standardization. The possibility that the operator is not yet a lambda matters before the step.

### An actual family of such marks

In the generating code from test one mark

    (p C Q) I(X)
    C = λT:e.(X → T) → e
    p : ΠH:(e → e).H (e → B) → H X .

Here X is the formal next function applied to w, and Q has X in place of Xᵢ₊₁. No product comparison of X is used when setting this mark. It is the final application that is marked. Under any ordinary substitution, if p C Q reaches a lambda, evaluate p H t at fresh H,t with t:H (e → B), using the substituted p,B. This computation cannot diverge. It must return t alone. A constructor cannot have type H X, H with any permitted arguments has the wrong type, and an older head variable would survive substitution of C,Q and preclude a lambda. The head t cannot have operands. Thus p C Q reaches precisely Q by head steps, and any lambda reduct reduces from Q by head factorization. Its written domain has the required two products. This proof is valid even with extra variables in scope.

Set this mark in the translated product output that computes the f field, in every use of that formula. The occurrence has exactly the indicated ordinary data also in its **generic** scope, by the two-field substitution and the projection calculation. No mark on the operand code r is needed. In the actual computations of test one the successive last steps are marked. Indeed the head calculation of each projection returns the indicated output from a product, retaining the mark under the continuation lambdas. On the fresh probe the selected g head is the fresh variable itself, so with the actual continuation substituted it is this occurrence of the continuation which receives the three operands. At p the fresh t path returns the actual Q, retaining the final application to the identity. The annotation there is from the code of this continuation. Its next f projection carries the same marking scheme, by substitution of the actual tuple at the next domain. Equal syntax elsewhere in the supplied operand would not suffice to justify this ancestry.

## Third test. Every order must use a new identity

For marked raw terms define W(t) by an infinite sequence starting at t. Require a finite weak-head path to a product. Select a marked beta contraction on that path with operand I(Y) and continue with Y, retaining its marks in the actual scope. The step may have trailing operands. Do no work inside Y before restarting. For the fixed application in test one, success implies W by test two. We do not assume this implication for arbitrary terms with P.

**Reflection.** Suppose t is ordinarily typed, ready and marked as in test two. If W(tρ) holds after any raw substitution of possibly marked terms for free variables, W(t) holds. Indeed each step to the first product is copied identically after substitution. No inserted occurrence can have supplied one of these head redexes since the open computation reaches a product. The selected mark comes from the open path. Its operand there is I(Y) already, and the next term in the instance is Yρ. The open Y is ready and satisfies test two, so repeat. This uses just the given infinite sequence of choices.

**Theorem.** Suppose t is ordinarily typed with marks as in test two and W(t). Every finite compatible reduction to any literal product includes a marked step which in its own scope contracts

    (λu:(Πz:T.Πv:D.E).b) I(Y)          with W(Y) .

The terms and marks are those **actually present** at that step, before subsequent substitutions. In particular, allowing reductions under arbitrarily many binders does not waive the condition on Y.

### Proof by projection of one contraction

We show preservation of W by a single step not of that kind. Use a second, temporary mark called paint. Paint only the redex contracted by that step. Follow the given sequence for t on the left, with the original choices. On each weak-head path carry paint on surviving applications, copying it in substituted arguments. Carry it to the selected annotation too. A painted application remains a redex until contracted or erased.

At every painted node just before a head contraction, the redex is an instance of the original one up to renaming and weakening. Indeed weak-head evaluation does not change the inside of a surviving painted redex. It can supply enclosing variables or copy a whole argument with such a redex. Entry into an annotation just restricts the positions retained. This argument concerns the left sequence **before** developing any paints. Even if painted copies nest, their open variables may receive arbitrary expressions.

None of the selected contractions is painted. Otherwise the original step was marked, its original annotation Y was ready by test two, and the current annotation is an instance of Y with W. Reflection gives W(Y), contrary to the step chosen for painting.

On the right take the complete development of just the paint at each left state. Descend structurally under every constructor and at a painted redex substitute the developed argument into the developed body. This commutes with substitution of painted terms, by induction with the substitution composition law. Redexes newly made by substitution do not acquire paint on their application node. For a painted head step the two developments coincide. For any unpainted head step the right side takes exactly one head step. Its function is still a lambda, and the trailing applications are unpainted since their operators on the left were applications. This gives the finite right path to a product. The selected step was unpainted, so is still taken at the same marked application with the developed identity. Its annotation is precisely the development at the next left restart. Thus the choices give the required infinite sequence on the right. The first developed state is exactly the proposed one-step reduct.

Iterate this argument, using preservation of the conditions of test two. A literal product fails W. This proves the theorem. It matters that we propagated copies of the original painted occurrence along the left computation. An arbitrary later reduct of its annotation need not satisfy the same negative hypothesis.

## Fourth test. One or many enclosing products

A comparison for an identity can first change the body assignment Y. After abstraction it can change the assignment Πz:Y.B as a whole. It would be too restrictive to require a literal product at each of these intermediate steps.

For a nonnegative integer k define Wₖ(t) on terms with the marks of test two. Expose k products in order by weak-head evaluation, continuing inside each codomain with the binder retained. Require W at the expression reached after the kth field selection, **before** any further evaluation. If an exposure fails, Wₖ fails. In particular W₀ is W. This definition is for a chosen marking. Use `HasWₖ` for the existence of a marking satisfying test two with Wₖ. Equivalently mark every application meeting those two local conditions, since adding marks cannot invalidate a chosen path. Changing the ambient declarations by ordinary conversion preserves the test. So does unused extension, in both directions. For the latter, an ordinary map out of the shorter context extends into a further target extension by sending extra variables to variables at the specialized declarations. The condition on lambda reducts can thus be checked before or after weakening. The raw paths themselves are independent of the extra declarations.

Here are the two directions for a compatible beta step t → u on ordinarily typed terms, transporting marks from t to u.

1. Wₖ(t) implies Wₖ(u) unless the step contracts a marked beta with W at its identity annotation in the scope of the step.
2. Wₖ(u) implies Wₖ(t) **with no exception** for these transported marks.

For the first implication prepend k head paths with field selections to the proof of test three. They introduce no new chosen marked events. Taking the codomain commutes with development when the left expression is a product. Entering that field merely extends the scope, as already permitted in the reflection argument.

For the second implication paint the step again. Start with t and its development u. Each time the right requires a product on the head path, the left can reach a product by ordinary reduction, by first developing. So its weak-head path reaches one by standardization. Develop along this left path as before. The right path to the product is precisely the image, with painted steps omitted, by determinism. This passes each of the first k field selections. At W choose the given right event. Its corresponding step on the left is unpainted and **already marked**. Indeed development preserves the mark of a retained application, including a copied application. Conversely at an unpainted head step the application producing the corresponding step on the right is this very node. Its left operand in function position is already a lambda, its argument already I(Y) by the requirement on the left mark. The right continuation is the development of Y, so repeat. No assumption about reverse closure of markability for arbitrary expansions was used.

Thus along a forward step losing HasWₖ one can take a specific marked identity redex with W(Y). Along a **reverse** step losing HasWₖ, at least one marked application used by the successful sequence on the contracted side must be **new**. More precisely mark maximally on the expanded side and transport the marks. Every successful choice of the sequence with maximal marks on the contracted side must use an application without a transported mark. Otherwise the second implication applies. This includes events at later restarts. At the corresponding occurrence in the contracted term the missing mark is a syntactic application meeting the two local conditions. No claim is made that this occurrence is already a redex.

## Fifth test. A reverse step is compulsory

Read a typed equality proof as a zigzag of individual compatible beta steps. Use the beta rule as a single edge, reverse at symmetry, concatenate at transitivity and lift through a constructor at structural equality. Change the fields one by one, for definiteness from left to right. At a type change of an equality use the path for the underlying equality. The sort and variable cases give empty paths. This procedure may pass through terms for which no typing premise was explicitly written. They are all ordinarily typed. For example an argument or domain changed first by a path is convertible to the old one. Ordinary application uses conversion at that position and at the instantiated return, and under a changed domain use ordinary context conversion. With the formation and correctness rules this gives ordinary typings at all lifted steps. In ★ every ordinary assignment has a sorting, including e itself.

Each **forward** step, even when arising under two reversals, therefore uses a beta rule literally present in the equality proof. In particular the proof contains the typing of the actual argument at the actual written domain, with no substitution into the proof. Along a lift under binders the local context can differ from that in the beta premise by ordinary conversion. The raw terms do not change beyond bound renaming. This is the important distinction from projecting the comparison to a common reduct by confluence.

**Claim.** If a typing proof in this system has conclusion

    I(Y) : Πz:T.Πv:D.E                    HasW₀(Y),

then in that finite proof some identity typing of the same kind, possibly the initial one, has a conversion containing the following event. In the path read towards the final expected type there is a **reverse** step which loses HasW₀ in a body conversion or HasW₁ in an outer conversion. The new-mark conclusion of test four applies at that very edge.

Strip the final typing conversions to the literal identity introduction and then strip the body conversions to lookup. There is an equality path from the weakened Y to the actual assignment of z used at introduction. Start with HasW₀ there at lookup. If it persists to the introduction, the introduced product has HasW₁ by choosing the same marks in its codomain. Continue at depth one along the outer comparisons. The final product does **not** have HasW₁ since its literal codomain is a product. There must be a first loss in one of the two paths.

In the reverse case this gives the assertion. In the forward case test four forces the beta rule at the edge to have a premise

    I(Y′) : Πz′:T′.Πv′:D′.E′              HasW₀(Y′) .

Here HasW₀ transfers to that premise by ordinary context conversion. The proof of this typing is a **proper subtree** of the original proof. Continue with it. This process terminates by the number of proof nodes and can terminate only with the asserted reverse step.

This is a restriction on **every** proof of the indicated identity judgment. It allows arbitrary conversion chains before and after introduction and unrestricted reductions at any internal positions. In particular presentations allowing only typed forward changes at these two places, recursively including the beta premises of those changes, cannot supply a successful fixed operand via such a judgment. Plain R assignment reduction does not require a beta premise, so it would be wrong to infer this directly for R.

### Starting without an identity judgment

The same condition is necessary somewhere in every judgmental equality proof between an expression with HasW₀ and any literal product. Read the proof in that direction. There is a first loss at depth zero. A forward loss supplies a proper identity typing to which the claim applies. A reverse loss gives the new-mark condition immediately. In particular a responsive operand gives actual ordinary equalities to products at the applications in test one, and these equalities have finite typed proofs by Theorem 4.5. This shows why choosing the typed presentation alone cannot establish the hoped-for descent.

## Sixth test. The first disagreement in a proof

One can eliminate a natural way to produce the reverse step. It is essential to use **both** premises of the typed beta equation.

Generalize HasWₖ to HasW at any word in the letters d and c. At each letter evaluate to the first product and select its domain or codomain respectively. Retain the binder only for c. At the end test W before further changes, as in test four. The empty word tests W itself. Test four holds for words by the same proof, since development commutes with selection of a domain too. These tests refer to the written expressions in their ordinary scopes.

Call a typed equality a disagreement if its left and right expressions have different answers for at least one word. A successful fixed application yields such an equality to a literal product. Choose an equality subtree with a disagreement of **least number of proof nodes** in the given proof. No equality in any proper subproof can disagree, in either direction. In particular, in all proper **typing** subproofs we have the following.

1. At a variable the actual assignment agrees at all words with its declaration, weakened to the current scope.
2. At a lambda the actual assignment agrees at all words with the product at introduction. Its answers on words starting with d are exactly those of the written binder domain on the remaining word.
3. In a proof of I(Y):A, if Y has HasW at the empty word then A has HasW at c.

Indeed strip all final conversions. None of them can change an answer. For item 3 apply item 1 to the body too, and use invariance under weakening. No estimate for the size of a substituted proof enters this argument.

Choose an unequal word and read the comparison path from yes to no. The first loss is reverse by test four and item 3. At a forward loss the actual identity would have a type starting with two products, negative at c, in a proper typing subproof. Write the reverse edge as the undoing of

    (λx:A.M) a  →  M[a/x] ,

lifted into its surrounding syntax. Select a successful sequence on the contracted side. At least one of its selected applications was not marked by transport from the expanded side. Consider such a new mark at its **original position in that contracted expression**, before any head computations in the sequence. Its operand is I(Y). If Y is ready there, it has HasW at the empty word. Indeed on the way to the selected consumption its copy has been subject only to substitutions and weakening. A head path does not reduce the argument of a surviving application. The rest of the sequence gives W at the actual image, so test three reflects it back. This uses the maximal marks within the annotation, which need not have been transported from the expanded expression.

### A parameter supplied by an identity

Suppose the new mark came from an occurrence

    q x              in M,              a = I(Y) .

Its operator in the contractum is q[a/x]. We have actual typing subproofs at both occurrences, including a proof of I(Y):A and one of q x in the scope of x and any intervening binders. Let Πu:D.E be the product used at that application. Then

* A and D agree at every word in the scope of q x,
* **if A is convertible to a two-product tower, D must have HasW at c**,
* **q cannot itself be a written lambda**.

The first statement is item 1 at x. For the second, the comparison at I(Y) forces Y ready just as in test two. The preceding reflection gives HasW on Y. Drop unused binders, use item 3 and the first statement. In particular this excludes every literal two-product A.

For the third suppose q = λu:J.b. By eligibility of the new mark, J[a/x] begins with two products. The substituted term is a lambda, so both product constructors already occur in J. In the typing of q, ordinary generation and product injectivity give D convertible to J. Thus A is convertible to a two-product tower in the enlarged scope, which suffices as we can drop the intervening binders from readiness by renaming. But item 2 at word dc gives D the same answer at c as J, namely no. This contradicts the second statement. The same exclusion holds if q is a variable whose **declaration** starts with a product at such a literal domain, by item 1.

This directly excludes using the [generic comparison with a variable for the eventual identity](2026-12-15-conversions-needed-by-the-probes.md#eighth-test-match-the-whole-receiver) as a way of paying for the new mark by simply giving that parameter an actual identity at its written two-product type. The open step alone can still license a later instance in the earlier comparison test. The restriction here concerns a minimal disagreement in a proof with the actual beta premises.

## Seventh test. Read a comparison under the predicate variable

There is a useful extension of the preceding minimality argument. Besides d,c allow the following instructions, always after weak-head evaluation.

* At a lambda select the domain or the body, keeping its binder in the latter case.
* At a variable head select argument j, for any positive j no larger than the number of operands.

A wrong constructor or missing argument gives no. As above an empty remaining word tests W on the current expression. Test four still holds. The development of a lambda keeps the lambda, and the development at a variable spine keeps the head and the exact number of arguments. Each selection commutes with development. In the reverse direction standardization applies also to a lambda or variable spine, with the same head and arity in the latter case. Equivalently the usual projection of a head step across a reduction still holds with these terminal constructors. At a selected variable argument, as at a codomain, no new substitution is performed.

Choose a smallest disagreement again using all these words. Test six still applies to the new choice. It can start with a disagreement on **any** of the words, since the forward loss always forces a proper identity typing. There is now an additional restriction already on the literal equality evidence in a proper typing subproof.

In such a subproof suppose

    λH:A.λt:T.t   :   Eq(e → B,X)          where
    Eq(V,X) = ΠH:(e → e).H V → H X .

Then **X cannot have HasW₀**. At the outer introduction take the product's codomain, then both fields of the inner product and in each case take the first argument at the variable head. Comparing the two observations gives the same answer. Indeed the assignment of the inner lambda has the answers of its introduction product by minimality. This product has domain T and its codomain has the answers of the weakened T by lookup at t and minimality. Thus the words c d 1 and c c 1 agree. This reasoning works even if the particular T does not have a variable head. On the stated final assignment the answers are no at e → B and, if X has HasW₀, yes at X. This is impossible.

More generally any proper typing of a proof of this Eq that uses the two literal lambdas and returns a term at an assignment agreeing with its last variable's declaration at word 1 gives the same exclusion. On a successful probe, reducing the evidence to its two lambdas returning t and giving that syntax the equality type can therefore create a disagreement in the proof, even when the annotation T made before normalization was entirely arbitrary. There is no claim about the height of the proof after normalizing the evidence.

### Where can the new mark be?

For a particular reverse edge of test six keep the same notation M[a/x]. Parse the new application in the contracted whole expression before running its successful sequence. Exactly the following locations need attention.

1. An application wholly within a substituted copy of a cannot be new. Its local operands are as before up to weakening. The mark condition quantifies over all ordinary substitutions, and so is unchanged by this weakening.
2. If the application is from M, either the operand x becomes I(Y) as in test six, or the operand was already a literal identity. A lambda body becoming its own bound variable by substitution for an older name was that bound variable already. In the latter case the operator has **gained** the property of test two by specialization. The gain can also involve changes of the local declarations between x and that occurrence.
3. If the application encloses the changed position, either its operator has gained the property by that internal contraction, or its operand has just become a literal identity. In the latter case the contraction is at the root of the operand or at the root of the body of its outer lambda. These are the only ways to create the outer lambda and its variable body, respectively. A change solely in the annotation is insufficient. At positions outside these cases the mark is unchanged, since a compatible reduction of a declaration on its own leaves the ordinary substitutions available up to conversion.

Newness in this list refers to a selected application without an inherited mark. Its operator can compute on the path before selection. Only the identity argument has to remain a substitution instance up to that point. In particular it would be incorrect to use the mere fact that the **eventual** operator is a lambda to apply the written-lambda exclusion in test six.

## Eighth test. An identity supplied after the proof was written

A difficulty with the sixth test is the restriction on q. Even a beta **equation** can have a literal identity at one end without a literal proof of its typing. For example if Y with HasW₀ is convertible to a product P, put

    V = Y → Y       J = Y → P       q = λu:J.(e → e) .

Then q I(Y) has HasW₀, but q (I(V) I(Y)) does not. Both have ordinary sort e. In the second term the unique head step ignores its whole operand and produces a literal product. In the first term the same step is eligible, and one can restart in Y. This conditional example shows that if the desired Y exists, mere convertibility of the operands is inadequate.

We can **exclude the whole example as a smallest disagreement via application congruence**, even if both premise proofs use beta, symmetry, transitivity and type changes without restriction. This requires allowing instances while selecting the smallest disagreement. There is no claim that it excludes other disagreements elsewhere in a proof of the example.

### Which substitutions to allow

Fix the words of test seven. Compare answers in an ordinary target context. Say a term m at assignment A passes the following checks.

* If m is a variable v, A agrees with the actual declaration of v on all words.
* If m is a lambda with domain D, the answers for A at d followed by any word are those for D at that word.
* If m is I(Y), require **also** that the answers for A at c followed by any word are those for Y at that word.

The checks are vacuous on applications. In particular they say nothing as yet about a term which only *reduces* to a lambda. Call an ordinary typed substitution ρ coherent here if every image passes at the substituted declaration. Identities of contexts qualify. Lifting ρ under a new binder by a fresh variable at the substituted domain qualifies too, since all the earlier checks persist through weakening. Changing a target declaration by conversion preserves the word tests on fixed raw expressions but need not preserve the variable check that compares against that declaration. We use the indicated target declarations throughout.

Choose a smallest equality subtree **admitting** a disagreement under some coherent substitution. Start from the same ordinary typed proof as before. Such a subtree exists if we start with a disagreement, by taking the identity map. Size counts nodes of the original subtree. Every proper equality subproof agrees on every word after **every** coherent substitution into any ordinary target context. We do not bound the size of the substitution.

### Endpoint lemma

In every proper typing or equality subproof, **each endpoint passes at its assignment after every coherent substitution**. Here an ordinary typing has one endpoint. The proof is by induction on those subproofs. Ordinary typings of the endpoints follow from the ordinary rules, including conversion.

* Use coherence at variables, and agreement on the type comparison at either change-of-type rule. Symmetry and transitivity only select endpoints at the unchanged assignment. Sorts, products and applications impose no checks.
* At lambda introduction lift the substitution with a fresh v. The domain assertion follows from the product at introduction. For a lambda equality use agreement between the two domains for the second endpoint. In both cases use the **first** domain for the actual fresh variable. If the image of a lambda is an identity, its body in this extension is v. The induction hypothesis at that endpoint of the body gives agreement of its assignment with the declaration of v. Selecting c of the product gives precisely these answers. In the second endpoint use domain agreement once more and invariance under weakening. This proves the extra identity check.
* At a beta equation the application imposes no check. For the other endpoint extend the substitution by the image of the actual operand, using the induction hypothesis on its typing. The map is coherent. Apply the induction hypothesis to the typing of the body **under this map**. The term and its assignment are exactly the substituted contractum and substituted conclusion type by composition.

This proves the lemma. The proof also works at the chosen equality itself for the endpoint checks, as distinct from agreement between endpoints. No check requires coherent substitutions to be closed under composition with each other.

### Consequences and limit

At an application rule or application congruence in this tree, including the chosen equality, take any coherent instance. No endpoint of the application can be literally

    (λu:J.b) I(Y)         with J starting with two products and HasW₀(Y).

Indeed for the common product assignment of the function take the word d c. By the lemma this gives the negative answer from c at J. At the domain used to type the operand, the lemma gives the positive answer from Y. This also excludes the example above at application congruence. It excludes the same combination across endpoints, such as a lambda at the left function and the identity at the right argument. At a beta rule the argument check alone excludes this redex at the root. The calculation uses the domain as **written** after the substitution.

In particular for an instance of the selected beta equation, a new mark from q x in its body with the actual image of x an identity cannot have a **literal lambda operator at that position in the instantiated body** if the mark is selected on a successful sequence. Apply the argument at the original application typing subproof, extending by the supplied operand and then by fresh variables at intervening binders. Readiness and reflection give HasW₀ on the identity annotation. This now covers a variable q supplied with a literal lambda too. It does not cover a hidden application inside an image of the original substitution, or a q which first needs evaluation. At a general congruence the endpoints of a lifted intermediate edge need not be endpoints of the two premise proofs, so one must not apply this argument to them indiscriminately.

The issue is now sharp even for a single application. When q **computes** to a lambda, can the two answers at d c still be compared? A positive answer has to handle a returned assignment B[a/x], with dependent B and an actual argument a supplied by the computation. Merely comparing answers under a fresh variable gives no such substitution principle.

## Kernel check of the simulation in test three

The following input was accepted by Lean 4.33.1 with `lake env lean --stdin` in `formal/`. The three axiom reports use only `propext` and `Quot.sound` between them. In this encoding `sort none` represents e. The two other sort tags are used in `op` to encode ordinary application nodes with or without the persistent mark. A plain application with a lambda on the left denotes paint. We omit the persistent bit at painted nodes because the left path is required never to select them. `Dev` erases a painted binder annotation without visiting it, which gives the same development since that field is discarded. `Step` is weak-head computation, `Pick` a selected step carrying its annotation. The latter is included in the former after forgetting that annotation, directly by the two constructors.

The conclusion of `simulate` is for **each finite number of restarts**, with paint on any collection allowed by `Dev`, including nested paint. The dependent conclusions of `walk` and `select` retain the residual relation. The infinite argument, the origin of the marks, eligibility in all ordinary substitutions, and the typed proof arguments above are ordinary proofs.

```lean
import FrontierResearch.Beta
namespace FrontierResearch.Follow
open Tm
abbrev T := Tm (Option Bool)
def op (m : Bool) (f a : T) := app (app (sort (some m)) f) a
inductive Dev : T → T → Prop
  | v {i} : Dev (var i) (var i)
  | e : Dev (sort none) (sort none)
  | a {m f f' x x'} : Dev f f' → Dev x x' → Dev (op m f x) (op m f' x')
  | l {A A' b b'} : Dev A A' → Dev b b' → Dev (lam A b) (lam A' b')
  | p {A A' b b'} : Dev A A' → Dev b b' → Dev (pi A b) (pi A' b')
  | paint {A b b' x x'} : Dev b b' → Dev x x' → Dev (app (lam A b) x) (b'.inst x')

variable {a b c d f g y : T}
theorem Dev.rename (h : Dev a b) (ρ : Nat → Nat) : Dev (a.ren ρ) (b.ren ρ) := by
  induction h generalizing ρ with
  | v => exact .v
  | e => exact .e
  | a _ _ i j => exact .a (i _) (j _)
  | l _ _ i j => exact .l (i _) (j _)
  | p _ _ i j => exact .p (i _) (j _)
  | paint _ _ i j => rw [ren_inst]; exact .paint (i _) (j _)

theorem Dev.map (h : Dev a b) {σ τ : Nat → T} (k : ∀ i, Dev (σ i) (τ i)) :
    Dev (a.sub σ) (b.sub τ) := by
  have up {s t : Nat → T} (q : ∀ i, Dev (s i) (t i)) :
      ∀ i, Dev (lift s i) (lift t i) := by
    rintro (_|i)
    · exact .v
    · exact (q i).rename _
  induction h generalizing σ τ with
  | v => exact k _
  | e => exact .e
  | a _ _ i j => exact .a (i k) (j k)
  | l _ _ i j => exact .l (i k) (j (up k))
  | p _ _ i j => exact .p (i k) (j (up k))
  | paint _ _ i j => rw [sub_inst]; exact .paint (i (up k)) (j k)

theorem Dev.plug (h : Dev a b) (p : Dev c d) : Dev (a.inst c) (b.inst d) := by
  apply h.map
  rintro (_|i)
  · exact p
  · exact .v

inductive Step : T → T → Prop
  | take {m A b x} : Step (op m (lam A b) x) (b.inst x)
  | pay {A b x} : Step (app (lam A b) x) (b.inst x)
  | more {m f g x} : Step f g → Step (op m f x) (op m g x)

inductive Pick : T → T → T → Prop
  | take {A b Y} : Pick (op true (lam A b) (lam Y (var 0))) (b.inst (lam Y (var 0))) Y
  | more {m f g x Y} : Pick f g Y → Pick (op m f x) (op m g x) Y

theorem walk (h : Step a b) (r : Dev a c) :
    ∃ d, Dev b d ∧ (c = d ∨ Step c d) := by
  induction h generalizing c with
  | take =>
    cases r with
    | a f x => cases f with
      | l _ z => exact ⟨_,z.plug x,.inr .take⟩
  | pay =>
    cases r with
    | paint z x => exact ⟨_,z.plug x,.inl rfl⟩
  | more _ i =>
    cases r with
    | a f x =>
      obtain ⟨_,m,rfl|p⟩ := i f
      · exact ⟨_,.a m x,.inl rfl⟩
      · exact ⟨_,.a m x,.inr (.more p)⟩

theorem select (h : Pick a b y) (r : Dev a c) :
    ∃ d z, Pick c d z ∧ Dev b d ∧ Dev y z := by
  induction h generalizing c with
  | take =>
    cases r with
    | a f x =>
      cases f with
      | l _ j =>
        cases x with
        | l k v => cases v; exact ⟨_,_,.take,j.plug (.l k .v),k⟩
  | more _ i =>
    cases r with
    | a f x =>
      obtain ⟨_,_,s,p,q⟩ := i f
      exact ⟨_,_,.more s,.a p x,q⟩

inductive Steps : T → T → Prop
  | refl {x} : Steps x x
  | tail {x y z} : Steps x y → Step y z → Steps x z
theorem many (h : Steps a b) (r : Dev a c) : ∃ d, Steps c d ∧ Dev b d := by
  induction h with
  | refl => exact ⟨_,.refl,r⟩
  | tail _ s i =>
    obtain ⟨_,u,v⟩ := i
    obtain ⟨_,w,rfl|p⟩ := walk s v
    · exact ⟨_,u,w⟩
    · exact ⟨_,.tail u p,w⟩

def Test : Nat → T → Prop
  | 0, _ => True
  | n+1, x => ∃ l r Y A B, Steps x l ∧ Pick l r Y ∧ Steps r (pi A B) ∧ Test n Y

theorem simulate {n} (d : Dev a b) (t : Test n a) : Test n b := by
  induction n generalizing a b with
  | zero => exact True.intro
  | succ _ ih =>
    obtain ⟨_,_,_,_,_,i,s,j,h⟩ := t
    obtain ⟨_,u,v⟩ := many i d
    obtain ⟨_,_,k,p,q⟩ := select s v
    obtain ⟨_,g,w⟩ := many j p
    cases w
    exact ⟨_,_,_,_,_,u,k,g,ih q h⟩

#print axioms simulate
#print axioms walk
#print axioms select
end FrontierResearch.Follow
```

## Status and next question

These are informal conditional exclusions, with the separate kernel check above. Independent review examined the actual marks and the two directions of projection, the minimality arguments and both endpoints of equality under substitution. In particular the use of a literal operator in tests six and eight matters. The negative control in test eight assumes the very Y whose existence is at issue.

There is no proof that every [two-branch tree](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation) has the marked path of test three, or even that every [failure of historical EP](../research/claims/C089.md) has such a tree. The [paired-binder countertest](2026-12-14-head-test-limit.md) still applies. Neither the exact transport through a dependent codomain in an unbounded local context nor historical EP is settled. The [printed rule](../research/claims/C001.md) remains refuted.

Can one choose the substitutions and observations in test eight so that a function returning a lambda after head evaluation still gives the necessary domain comparison, while preserving the beta-premise induction at that same choice?
