# Splitting occurrences of sorts in an ordinary proof

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7720261400) · [Historical EP](../research/problem.md)

**Result.** Ordinary proofs with the same context and subject shapes can be paired when one table is weakly normalizing. If one table meets the C048 graph criterion, the other proof has a [reduction-only answer at the normal assignment](#fourth-test-what-this-proves-in-the-original-specification). The [recognition procedure](#fifth-test-can-one-recognize-the-hypothesis-from-the-shape) is partial. A [normal dependent call](#sixth-test-two-normal-dependent-calls) shows why this falls short of a general proof. Historical EP remains open.

## Plan before investigation

Try to prove the historical postponement property of a given ordinary judgment by labelling its finite derivation. Replace occurrences of each literal sort by copies of that sort. Permit distinct copies even in different uses of one axiom or one product rule. Preserve all ordinary rules, including the full conversions. If every derivation admits a splitting satisfying [C048](../research/claims/C048.md), project the resulting reduction-only proof and its possible last expansion by forgetting labels. For an ordinarily sorted [head witness](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation) it suffices that the display survive splitting.

Test whether choices at different conversions can be made simultaneously, even if those comparisons use no normal forms. Identify the equalities that cannot be split. Test dependent calls where one literal sort occurs in several roles. Check the limits of lifting on used arguments and on the [paired binder](2026-12-14-head-test-limit.md). Retain the original question about transport through an instantiated dependent codomain. Stop after at most eight unsuccessful tests.

## First test. Which comparisons must a fixed proof preserve?

Temporarily fix the whole ordinary proof tree, including its intermediate judgments, with a separate position for each occurrence of a sort. Include also the labels of the selected axiom and rule instances. Use the same label at positions required equal by the rules. This includes the copies made by substitution in application. To handle each conversion, choose a common reduct of its two endpoints. Compute the two paths with each label still carrying its origin. Identify the origins meeting at each sort of the common reduct. Quotient by these finitely many equalities and use just the indicated axioms and rules on the resulting classes. This gives an ordinary proof. Every splitting respecting those paths factors through this quotient.

**Failed extension.** Try for a finest splitting when the paths are left free. Take two splittings, keeping all pairs of labels. For a conversion, do the two labelled reductions to a common reduct given by the first splitting, carrying the second labels along. The two second projections here are still convertible, since both are reducts of the original second projections. Join them. Those new paths need not act alike on the first projections, which had been identical. The following lemma supplies the required extra argument.

**Proposed joining rule.** Terms over pairs of sorts with convertible projections in each coordinate would be convertible. First join the first projections, lifting the two paths to the actual terms. In the second projections one now has two terms of the same shape, still convertible. Take a common reduct by possibly different paths. On the common underlying shape these are two reductions starting at exactly the same term. Use confluence there to join their results. More is needed since the two reductions might have kept labels from different positions.

To see that one can synchronize, write the original two terms after joining the first projections as (F,G) and (F,H), where parentheses mean pairing **position by position**, and G ≡ H. Need there be a single path in the shape taking G and H to identical terms? Test this at a looping shape with a shift of the surviving labels before assuming the lemma.

The joining rule is **false for raw terms**. With all annotations a fixed constant sort, take

    D = λx.λa.λb.x x b a         V(r,s) = D D r s.

Use the same annotation label in both coordinates throughout. Compare

    V((0,0),(1,1))     and     V((0,1),(1,0)).

The first projections agree. The second projections convert by the three head steps swapping the last two arguments. But the left term uses only diagonal pairs and the right has off-diagonal arguments. On the right, mark those two arguments by distinct free variables. Every reduct still contains both marks. Indeed all lambdas are non-erasing, a property preserved by substitution and contraction here. Replacing the marks by literal sorts preserves and reflects the reduction paths. Choose the fixed annotation diagonal. Thus no common reduct exists. This does not give a typed cycle or even two typed comparisons. It rules out the proposed raw justification.

There is a way around this problem for the graph test in question. If either projection has a normal form, the paired term does too, by following the very same reduction addresses. Its normal form projects to **both** normal forms. Consequently two paired terms with convertible projections agree up to conversion if one projection normalizes. In particular a fixed proof in which all compared expressions have normal forms has a finest splitting with the paths left free. Just choose reduction to normal form at each comparison. Any splitting preserving convertibility necessarily respects these paths by confluence. We use a stronger result below that does not require the two proofs to have matching intermediate judgments.

## Second test. Does the graph hypothesis already give normal forms?

**Yes.** Use the graph in [C048](../research/claims/C048.md), with edges from the result to each input of a product rule. A sort p is active if there is an axiom p:q and a product rule with second input q. A result is a sort occurring as third component of a rule. Call a table good here if no closed directed walk using an odd number of domain edges can reach an active result. A path of length zero to that result counts.

**Claim.** In a good table every ordinary legal expression has a β-normal form, annotations included. We give the changes to the ordinary arguments of [C045 §§2–7](../research/claims/C045.md#2-handling-a-reduction) and [C048](../research/claims/C048.md#proof). This strengthening has no new Lean check.

Write WN(m) for existence of a normal form. Replace handling **throughout** those arguments by the conjunction

    WN(m)    and    ∀n, m ↠ n implies ∃v V, n ↠ v and T ↠ V and Δ ⊢R v:V .

Use the same D-valid source and R-valid actual context. The following checks give the details of the change.

* WN is invariant under conversion by confluence. Renaming variables, even noninjectively, preserves a normalization path and normality. If f has no lambda reduct and f and a have normal forms, their juxtaposed normal forms form a normal application. This gives the three handling laws, including neutral application. No typing of a normal form in R has been assumed.
* Require every candidate to imply the new conjunction and contain every neutral satisfying it. The largest candidate is the conjunction itself. The product interpretation still defines a candidate by the neutral application law. The evaluation and substitution equations are structural as before. At a type of a sort that is no result the original proof of neutrality uses only the second conjunct. Hence all candidates there still agree. Comparison at safe representatives, those sorted at sorts unable to reach any active result, uses that agreement at applications and both variances of the product argument unchanged.
* In the two-bound proof, use the strengthened condition on the actual subject in the basic conditions of every node. The calls still use ordinary arguments and conversion. No extra condition depends on either bound. A gap still has a call and no safe representative. The sort marks, comparison of ordinary assignments, parity refinement and fixed point of [C045 §5](../research/claims/C045.md#5-solving-the-equation-in-a-finite-table) with the safe representatives of C048 follow verbatim. In particular clarity at a product still follows from clarity at both children via the call at a hypothetical gap. The product membership laws use conversion, persistence, the candidate at the fresh variable and neutral application, all checked above.
* In [the fundamental induction on R](../research/claims/C045.md#7-from-r-proofs-to-the-exact-judgment), sorts and actual variables are normal. At a product or lambda use the original extension by a fresh actual variable at an R-sorted reduct of the realized domain, with the largest candidate. The domain induction gives WN of the realized domain. In this extension the codomain induction for a product or the body induction for a lambda gives WN of its realization under the binder. The fresh image is just the new variable. Thus the original realized product or lambda has a normal form by reducing its components. Keep the original argument for the second conjunct, including requesting the body's reduced assignment from the codomain induction at a lambda. For membership on application of a lambda in a future, the realized body with the argument substituted qualifies by induction. Conversion transfers **both** conjuncts to the redex. The other application case uses the product law. No normalization of arbitrary substitutions into normal forms is required.

At the two identity maps this gives WN of every R subject. Restrict a D proof to its finite support, which is still good. By C048 there is an R proof of the same subject at some assignment in that table. Hence it has a normal form. Apply ordinary correctness of types also to cover assignments, including bare sorts, and context validity to cover declarations. This argument uses only the already established EP theorem in good tables. It makes no normalization assumption about a term in a general PTS.

## Third test. Two different ordinary proofs

The next statement needs only ordinary weak normalization in the **second** table. Let P and Q be any two specifications. Their product P × Q uses pairs of sorts and an axiom or rule precisely when both projections are axioms or rules respectively. A shape forgets all sort names but keeps every other constructor including all annotations. If two terms have the same shape, pair corresponding positions, written ⟨m,n⟩. Likewise pair contexts, consistently renaming bound variables. Pairing commutes with substitution. Any reduction path of a projection lifts to the paired term by the same addresses.

**Pairing lemma.** Suppose every ordinary legal expression of Q has a normal form. Suppose

    Γ₁ ⊢D m₁ : T₁   in P          Γ₂ ⊢D m₂ : T₂   in Q,

where the contexts have the same shape and the subjects have the same shape. Place **no matching requirement** on the assignments or on the proof trees. In the paired context there is an ordinary assignment to the paired subject whose projections are the normal forms of T₁ and T₂. In particular T₁ has a normal form, even in the case of a nonfunctional P.

### Sorting a normal assignment again

Use this auxiliary observation in a D-valid paired context. Suppose N is normal and has some D sort in the product, and each projection has D sort tᵢ in its projected context. Then N has sort (t₁,t₂) in the product. Induct on N.

* At a literal sort pair the projected axioms give the result by definition. A lambda cannot have a sort.
* At a product use the two desired formation rules from generation at the projections. Generation at the existing product sorting gives the initial component sortings needed for induction. Use the codomain induction under the actual, unchanged paired domain and combine the new premises.
* The remaining typed normal forms have a variable head. A sort or product has only sort assignments up to conversion, so cannot be the head of a nonempty application. A variable spine has unique assignment up to conversion by lookup and induction using product injectivity. Project the initial D proof to each side. Thus the two initial sorts are already the desired ones, by irreducibility.

Any ordinary assignment U in the product known to project to types convertible to Tᵢ gives the claimed normal assignment. Indeed T₂ normalizes by hypothesis, so the second projection of U does too and that reduction lifts to a normalization of U. By correctness of types, reducing a D assignment is allowed by subject reduction on its sorting and ordinary conversion, or is trivial for a literal sort. The first projection now gives the normal form of T₁ by confluence.

### Induction on the common subject

Assume the paired context is D-valid. We construct an assignment up to projected conversion, normalizing at any stage by the preceding paragraph. Use ordinary generation separately in each projection. All products and conversions in the following argument are in D.

1. A variable uses paired lookup, a sort uses the pair of axioms. For a product subject use induction on the two domain sortings, then on the two codomain sortings under the newly extended context. Both answers are exact pairs of sorts. Pair the formation rules.
2. At an application, generate the two assigned products of the function and the typings of the arguments at the respective domains. By induction on the function, it has the pair of normal forms of those products. This is a product Πx:A.B with normal domains and codomains in both projections. Induction on the arguments gives precisely A by uniqueness of normal forms. Apply the function at this product. Each projection of the result is convertible to the respective original codomain instantiated at the **unchanged** argument. This uses compatibility, without any normalization hypothesis about substitution in general.
3. At an abstraction with written domains Aᵢ, generation on each side supplies a body assignment Bᵢ and a formation of Πx:Aᵢ.Bᵢ. Invert those formations, obtaining sorts pᵢ for the domains and tᵢ for the codomains. Domain induction extends the paired context by x at A = ⟨A₁,A₂⟩ sorted at (p₁,p₂). Body induction gives the body a normal assignment N projecting to the normal forms of Bᵢ. Ordinary subject reduction on the two codomain premises gives the projected sorts tᵢ there. If N is a literal sort, pair the two axioms. Otherwise correctness of types in the product gives N some sort. The auxiliary observation then sorts N at (t₁,t₂). Pair the formation rules to sort Πx:A.N and introduce the lambda. Its assigned product has both required projections up to conversion.

To obtain paired validity, induct separately along the two contexts, applying the proved subject statement to the declaration sortings in each already paired prefix. This works at every finite length. It also shows that the projection of an initial proof used in the auxiliary observation is legitimate. No product of two arbitrary conversion witnesses is used.

If even the requested T₁ and T₂ have the same shape, we can pair them exactly. When they are literal sorts the normal answer is exact. Otherwise pair their ordinary sortings by the lemma. The resulting sorted pair reduces to the normal answer, so ordinary conversion is available. Thus with weak normalization on one side the product characterizes ordinary typability of a pair by typability of its two projections.

## Fourth test. What this proves in the original specification

Let Γ ⊢D m:T be arbitrary. Require just one auxiliary ordinary typing with the shapes of Γ and m in **some** good table Q. It can have a different assigned type, sort names and choices about conversion. The original specification P need not be good, functional, finite or normalizing.

**Conclusion.** The normal forms m₀ and T₀ exist. In the unchanged Γ we have

    Γ ⊢R m:T₀       and       Γ ⊢R m₀:T₀ .

Every reduct of m has this same normal assignment by R as well. When T is a literal sort or is normal this proves the historical conclusion exactly. For a nonnormal T, the same shape condition separately at Γ and T suffices for the possible last expansion. The second auxiliary table may differ from the first one.

Indeed the product P × Q is good. An odd walk and path down to an active result project to those in Q, preserving each choice of edge even at repeated vertices, and the required rule and axiom instances project too. Use the second test and the pairing lemma to obtain an ordinary paired typing at the paired normal assignment. C048 now returns that assignment in R since it is normal. Project the first component. For any reduction of m, lift the path under pairing and apply ordinary subject reduction in the product, then C048 and projection once more. Normalization of m follows by lifting normalization of its auxiliary subject. For the expansion premise use ordinary correctness of types and apply the result to T at its literal sort. No condition on a fresh supply of local variables or their number has been used.

This also describes a check on the [normal telescope test](../research/claims/C089.md). If the instantiated expression Eσ with its target context admits **any** ordinary typing of the same shape in a good table, Eσ itself has R sort e, as do all its reducts. Apply this also at any one reduct if the aim is only a sorted reduct. For the five- and seven-node tests apply it to the actual target judgments after ordinary transport. Even the weaker conclusion of some R assignment suffices there. It would not suffice to give the two argument and function shapes separate unrelated typings in place of a typing of their application.

## Fifth test. Can one recognize the hypothesis from the shape?

One need not search through auxiliary specifications or through trees of conversions. Here is a partial construction on the two finite shapes (context, subject). On success it gives a single finite table to test. It may run forever computing a normal form. This is an ordinary mathematical algorithm, with no implementation or totality claim.

Give each literal sort in the input a separate variable for its eventual name. Record only equations of names and demands for axiom pairs and product triples. Each instruction to choose an axiom target or a product result allocates a fresh name and records that demand. Never reject a pair of demands merely because they have different outputs. Use deterministic normal order for normalization including annotations. At this stage names act as literal sort constants. Any assignment of names to sorts commutes with each step, preserves and reflects redex positions and normality, and gives the same normal-order trace up to changing the names.

### A subsidiary calculation

For a normal N **already known to have some ordinary sort**, compute a possible sort of N as follows. In this calculation regard the literal sort case as a request for an axiom even when N is known only to be a bare sort.

* At a bare sort choose an axiom target.
* At a product calculate a sort for each component under the appropriate context, then choose a product result. The components are known sortable by generation.
* At a variable spine start from the actual declaration of the head. For each argument expose a product by weak head reduction, take the codomain and substitute the argument. At the end expose a literal sort at the head and return its name. Do not call the main procedure to type the arguments here.

Reject any impossible constructor or failed head exposure, allowing also divergence. Where the sorting premise holds, each intermediate type calculated for a spine is convertible to the one in its typing by lookup, application generation, confluence and product injectivity. A type convertible to a product exposes one, and a type convertible to a sort exposes that literal sort. Thus this calculation is sound for every choice meeting its recorded demands, and can realize **any** desired ordinary sort by selecting the actual formation rules used. The induction only enters smaller normal products' fields. It uses the premise about the whole spine, since exposing a result alone would not check the arguments.

### Main calculation

First take each declaration in order and then the subject. For a declaration or other required sorting, ask for its calculated assignment to be a literal sort. Return a **normal** assignment for each expression.

1. On a literal sort choose an axiom target. On a variable normalize the indicated declaration.
2. At a product, require literal sorts for the two components, extending by the written domain. Choose a product result.
3. At an application require the calculated type of the function to be a product. Equate the calculated type of the argument with that product's domain, rejecting different shapes and recording the corresponding name equalities otherwise. Substitute the actual argument into the codomain and normalize.
4. At a lambda require a domain sorting and calculate the body's assignment N under the written annotation. Use the subsidiary calculation to sort N. Choose a result for the product rule on the domain and that sort. Return the product of the normalized domain and N.

On termination without rejection use the equivalence classes of names as the table, with exactly the recorded demands as axioms and rules.

**Exact criterion.** A typing of the two shapes in some good table exists if and only if this procedure finishes without rejection and its table is good.

For soundness, in fact take any assignment of names satisfying all the equations and demands in any table. Induct on the main calculation in valid contexts. Lookup permits normalizing the assigned declaration by ordinary reduction of assignments. At an application use the exact equality of domain and argument assignment, then reduce the instantiated assignment. At a lambda, ordinary correctness at the already typed body makes N a bare sort or sortable, precisely the subsidiary premise. Form the product with the written domain, introduce the lambda and reduce the assignment to its calculated normal form. Other steps are the corresponding ordinary rules. This applies to the quotient table itself.

Conversely start with an ordinary typing of these shapes in a good table. Fix the input names by that typing. By induction on the common syntax we can assign the new names so that each result is the normal form of the assignment in the chosen generation. Every needed normalization succeeds by the second test, compatibility with naming and normal-order normalization. The argument and domain coincide after normalization at an application, and the computed instance is convertible to the original assignment. At a lambda choose the product rule of the actual introduction. Its codomain reduces to the calculated normal body assignment by induction, so ordinary subject reduction supplies precisely the desired sort in the subsidiary calculation. In the context use the given declaration sortings. Thus the quotient table maps by a function preserving axioms and rules to the good table. A prohibited walk with its witnesses would map to one there. This proves the criterion even when no fixed initial derivation tree has been provided.

In particular there are no choices of reductions in annotation comparisons left to coordinate. This does **not** decide arbitrary ordinary type checking or even the failure of the graph test if a requested normalization runs forever.

## Sixth test. Two normal dependent calls

Work in ★ with its axiom and rule. Put

    H       = ΠX:★. X → ★
    K       = H → U
    T(v)    = Πx:H. Πz:x U (v x). x (x U (v x)) z
    g       : Πv:K. T(v).

Take closed normal U:★ and b:K in R. These are [C088](../research/claims/C088.md) calls g b with literal product assignment to g. Indeed under v:K, x:H the expression v x has type U, so x U (v x) has type ★. Applying x to this last expression accepts z at exactly its written type and returns ★. We use the two instances below. The declaration, the argument and g b are normal. The return T(b) need not be. The same examples can be weakened over arbitrarily many older declarations.

**A positive case.** Use U = ★ and b = λy:H.y ★ ★. The graph of ★ itself violates C048. Nevertheless one can type T(b) in a good table. Keep one literal p throughout in place of ★, with p:p. Each new product formation may take a fresh output name with a rule using the two already obtained inputs. Type the written H, the application y p p at p, the introduction product H → p, the corresponding applications to x, and finally the product over z and the product over x. No product needs assigned sort p. More explicitly with distinct fresh sorts a,c,d,f,j the rules suffice

    (p,p,a)     (p,a,c)     (c,p,d)     (p,p,f)     (c,f,j).

Here H:c, the introduction product has sort d and the two last products have sorts f,j. No closed walk exists. The fourth test therefore sorts the original T(b) and every reduct in R, including its normal form. The context with g is unnecessary for that sorting. For a check with g present, also allow (d,j,k) with k fresh to form its declaration, using the same choices under v. None of the added rules is needed in ★ itself.

**A limitation.** Use U = H and b = λy:H.y. The normal return is now

    W = Πx:H. Πz:x H x. x (x H x) z .

It has the displayed direct R formation in ★. Yet **no** table satisfying C048 can even type its shape. In a putative typing write the lifted declaration of x as ΠX:p.X → q. Look at x (x H x) under the second binder. The inner occurrence of H must be assigned p, and its shape is a normal product. Giving it as argument makes the next requested type that very product. Passing x forces this product to be convertible to the declaration just displayed. Both are normal, so they coincide. The return q of the inner call is then used at p, forcing q = p. These conclusions follow from ordinary generation and product injectivity, regardless of inserted conversions.

Consequently ΠX:p.X → p must have sort p. Its formation forces axioms p:c and p:d, and rules

    (p,d,r)     (c,r,p).

There is an odd return from p by the codomain edge to r and the domain edge to p. The sort p is an active result by p:d and the first rule, and by the second rule. Equalities between any of the displayed names do not remove the witnesses. The obstruction is forced by the actual dependent call, even allowing every other occurrence a different label. It is not caused by a discarded declaration. W is normal, so looking at another reduct of W cannot help. Any lift of T(b) in a good table would moreover lift its reduction to W, which has just been excluded.

This is a limit of the criterion even for an exact normal supply. It gives no failure of postponement.

## Seventh test. Both head branches and paired binders

The [two-branch predicate](2026-12-15-use-both-annotations.md#fourth-test-pull-a-whole-infinite-tree-back-through-a-substitution) is insensitive to sort names. A successful infinite tree at an ordinarily sorted input would therefore exclude any good typing of its shape. Indeed even an arbitrary ordinary assignment to a term reaching a product gives a sort assignment, by ordinary subject reduction, product generation and conversion. Indeed the original assignment converts to a sort. Unless already literal, it is sortable by type correctness and reduces to that sort, giving the target sorting by subject reduction. Apply this to the auxiliary typing and use the head obstruction and C048. Alternatively, WN alone precludes an infinite tree since the predicate survives reduction and one could descend through proper subterms of a normal form.

This necessary condition can hold throughout arbitrarily long **finite** tests. Put

    B₀ = W                  Lₙ = ★ → Bₙ
    Bₙ₊₁ = Πk:((Lₙ → Bₙ) → ★). k (λh:Lₙ. (I(Lₙ) h) ★),

where I(A) is the written λy:A.y. By induction these are R-sorted. Each use of h returns Bₙ and the introduction and k application use the indicated products. The two children of Lₙ₊₁ both equal Lₙ up to weakening. At L₀ the test fails since W has a product inside its outer binder in place of k applied to a lambda. No Lₙ admits a good typing of its shape by generation at the embedded W. These are separate finite inputs.

The [paired-binder countertest](2026-12-14-head-test-limit.md) prevents an inference from a general loss to the presence of the head display. Check also what it does to this graph obstruction. Replace each binder by itself followed by a dummy binder d:w and each application f a by E(f) E(a) t under w:ξ,t:w as in that note. There are no redexes in E(W). In a typing of its shape, write the declared type of x as

    ΠX:p.Πd:w.Πu:X.Πd′:w.q.

As before the inner E(H) must be assigned p. After consuming t, x must have that E(H) as type up to conversion for the next application. Both products are normal, hence equal. After the next t the inner call returns q, required at p by the outer use. Thus the displayed product with q = p must have sort p. Follow the codomain edges of its first two products, then the domain edge of the third to return to p. The innermost dummy product has second input a sort d₀ with p:d₀. Again p is an active result. Hence the paired shape has no good typing either, although the first head inspection fails. The proof uses just the dummy insertions in this example. It does not assert that all failures of a graph test persist under that translation.

## Outcome

Independent review checked the strengthening of handling and the paired proof, including nonfunctional choices at normal products, the subsidiary calculation and the dummy binders. All new arguments are informal. The graph criterion for EP itself is from C048. The opposite direction printed in the question remains refuted.

This ends the attempt to solve the problem by assigning new names to sorts. Existence of the second typing would imply normalization of the subject. Even the normal result of a dependent call can force the prohibited walk in every typing of its shape. In the [application transport problem](2026-12-15-actual-applications.md#outcome-and-next-question) the actual domain and the argument can still require a join with no known sorting of the return after substitution. Can one exploit the comparison of two typings while retaining only **one** ordinary syntax, without the second normalizing specification?
