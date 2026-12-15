# Independent copies of a declaration

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7732166150) · [Problem](../research/problem.md)

## Plan before investigation

In [the actual argument tests](2026-12-15-stages-of-the-argument-test.md#second-test-a-first-conflict-in-the-given-proof), using the same argument twice in a single expression can require it in opposite classes. Try to lift the ordinary proof into a context giving separate variables for the two uses. Close by an R substitution that need not keep the two assigned types identical before the substitution. The first checks are polymorphic self-application and dependent later declarations. Test whether this both preserves an ordinary proof before identification and supports a single R proof afterwards. Try also to pull the two-branch head test back to a separated proof, keeping the assigned types and the actual supply of [C089](../research/claims/C089.md) in view.

The older [sort labels](2026-12-15-sort-occurrences.md) do not change which free variables coincide. The [naming test](2026-12-15-naming-terms-in-a-proof.md) supplies an auxiliary head for a compound expression. The [opening test](2026-12-15-opening-a-head-proof.md) removes computations that do not have to be recovered in the subject. Here require identification to restore the precise subject by an ordinary variable map, or by an explicitly stated substitution in an extended test. Count at most eight unsuccessful attempts before a pivot.

## First test. Free copies

Use D with ordinary conversion and R with assignment reduction only. In an R-valid target Θ one can interpret free names of a proof in Δ by **any** R-typed images at the exact instantiated declarations. Raw simultaneous substitution then preserves R, including arbitrary independent reductions of assigned types. The declarations need not be literally equal in Δ. For example copies of a single x:A in Θ may be assigned names whose declarations after substitution are distinct reducts of A. Conversely, reducing the declaration in Θ does not give the original lookup at A. [The Route A identification control](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7732362726) shows the corresponding asymmetry for the length of a different test. Here we are comparing typing derivations.

For the [normal obstruction to sort labels](2026-12-15-sort-occurrences.md#sixth-test-two-normal-dependent-calls) in ★ put

    H = ΠX:★.X → ★
    x:H, z:x H x  ⊢  x (x H x) z : ★ .

In the older test one cannot type this very shape in any table satisfying [C048](../research/claims/C048.md). Indeed at the second x as a function one must supply the declared type of x as the argument corresponding to H, forcing the odd return to an active product result. This refers to **the same** x in both roles in the inner call, and to using that result as the type argument of x again.

Give the last argument of the inner call its own name y. We can even exhibit the auxiliary typing. Let a,p be distinct self-typed sorts and H(t) = ΠX:t.X → t. Use additional distinct fresh sorts b,c,d. Take just the rules

    (a,a,b)   (a,b,p)   (p,p,c)   (p,c,d).

There is no directed cycle in the product graph. Then H(a):p and H(p):d. Take

    x:H(p), y:H(a), z:x H(a) y   ⊢   x (x H(a) y) z : p .

All declarations and the judgment work by R. Erase all sorts to ★ and identify y with x. This gives the original open judgment. One can recover its two surrounding products by the original formation rules. This use of identification is local to the open body, so it does not need a good typing of the entire product. The same simple separation applies to the usual x I x at I = ΠX:★.X → X, x:I, with the two copies of x in the function and operand positions. At I the obstruction to different **roles** need not be a C048 obstruction.

### Renaming and the display

Given a raw renaming, including identification of free variables, weak-head steps commute with it and reflect back one step at a time. This follows by induction on the position of the contracted lambda. No variable image can create a constructor. Likewise the direct and wrapped displays of [the two-branch test](2026-12-15-use-both-annotations.md#route-before-investigation) reflect and are preserved. Under each binder the new variable is fixed and no free variable can be sent to it. Thus the whole tree is unchanged even if the two child annotations happen to become equal. This also works while forgetting sort labels. A finite escape proved on the separated syntax applies after identification.

## Second test. Equality forced by an application

In ★ take

    A:★, B:A → ★, x:A,
    g:Πv:A.B v, f:Πv:A.B v → ★ .

In f x (g x) the two occurrences of x cannot be separated if one keeps the declarations up to independent copies of names. Even allowing copies of B one needs B₁ x₁ convertible to B₂ x₂. Both sides are normal, so the names agree. More generally this same obstruction persists whenever reduction to a common term must leave the two chosen names at the same rigid position. A shape with copied variables need not admit the ordinary application rule before identification.

This suggests allowing identification **at the domain comparison of the application**. For R inference, if the two inferred domains convert only after identification, we can join them there. That argument alone does not allow us to contract the redex in the separated syntax. The body could then use the argument at the original abstract type. We therefore distinguish the application occurrences at which the proof intends to contract from the others.

## Third test. A calculus for making the comparison only when needed

Here is a sufficient condition on a finite certificate. It applies to any PTS and uses copies of the same expression in two ways. External free variables can stand for values before the domain comparison. An argument in an assigned type can also carry different permissions to contract from the corresponding argument in the subject.

Fix an R-valid Θ. Use a supply τ of some external names by terms in Θ. Keep these names disjoint from local variables, which are bound as usual. At each external name y allow any collection of lookup types T in external names for which

    Θ ⊢R τy : |T|τ .

The bars below forget labels. The lookup types need no sorting premise. Local declarations are ordinary telescope entries with labels. All expressions are well scoped. By renaming if necessary take every local binder fresh for Θ.

### Permissions

Label every application and every lambda live or frozen. The only contraction is at a **live application of a live lambda**, keeping all surviving labels. Let ⇒* be its compatible reflexive transitive closure, entering **both fields even of frozen constructors**, and let ≈ be its conversion relation. All names are inert in this computation. Erasure sends ⇒* to ordinary reduction, also after τ.

This labelled reduction is confluent. Use simultaneous parallel steps under like constructors and allow a root step when both bits are live, contracting after parallel steps in both bodies and the argument, with the annotation discarded. Parallel substitution follows by induction, the root case keeping its two live nodes before substitution. Complete development contracts just the live pairs originally present after developing their constituents. Every parallel result takes a parallel step to this development. At a retained pair that was live, contract the two live nodes now. At a newly live pair use compatibility only. At a contracted pair use parallel substitution. These cases prove the triangle property and hence confluence, since each parallel step is a finite labelled reduction and covers each individual contraction. In particular products are injective for ≈.

Write T ≤ V if the trees agree except that some frozen bits in T may become live in V. Substitution is monotone simultaneously in the term and the substituted images. A reduction in T has a matching reduction in V, with ≤ on the results, by following its addresses. This also proves the assertion under binders, since beta at a live pair in T stays available in V. In particular one can project a reduct of T to the **same erasure** by reductions from V.

### Typing rules

Use ordinary axiom, lookup, weakening, formation and introduction on the labelled syntax, with the external lookups just specified. Require the domain and codomain sortings in the lambda introduction itself with the original rule. Either bit is allowed at the lambda. Change an assigned type to **any ≈-convertible type**, without requiring a sorting of the new type. This auxiliary judgment is not being used for ordinary correctness of types.

1. At a live application use f:Πx:A.B and a:A, returning B[a/x].
2. At a frozen application use f:Πx:A.B and a:C, requiring only

       |C|τ ≡ |A|τ .

   Return B[a/x] again, with the labelled a unchanged. Local variables remain variables in this comparison.
3. At a subject whose outer constructor is a frozen application or frozen lambda, permit changing an assigned T to any V with T ≤ V. In particular after a frozen application, the individual copies of a in its assigned return can acquire further live positions independently.

One may put arbitrary bits on the lookup types of external names as long as the R requirement on erasures holds. A local variable has its actual labelled declaration. Rule 3 is deliberately restricted to constructors which survive every substitution and every permitted reduction with that same frozen root. There is no requirement that ordinary erased application would respect such restrictions.

### The proof carried by a term

Use a decoration as in [C017](../research/claims/C017.md#decoration-and-its-typing). Keep all labels. At a lambda save a decorated copy of **the codomain B from its introduction** as an extra field in the same scope as the body. Use the decorations of the annotated domain, the body and the codomain from the respective premises. At a product or application keep the decorations of its two parts. Lookup and axiom store only their subjects. Weakening transports the decoration. Both conversion and rule 3 leave it unchanged. A decorative reduction is a compatible live contraction entering the extra fields too. A contraction consuming a decorated lambda drops its saved codomain, substituting the decorated argument into the decorated body. Dropping saved fields projects back to labelled syntax.

**Claim.** Suppose the decorated subject for a conclusion m:T is strongly normalizing for these decorative reductions. If Θ followed by the erased and supplied local telescope is R-valid, then in that context

    |m|τ has an R assignment |V|τ for some T ⇒* V .

The hypothesis concerns this one decorated subject. The assigned T, labels on external lookups, supplied values, and the term |m|τ need not normalize. For an ordinary requested type one may join a convertible inferred result with it. To perform a last expansion one still needs its R sorting or an exact answer. For a literal sort conclusion the answer is exact.

### Proof

First check substitution in a **labelled** proof, keeping its decoration. Structural renaming with weakening is immediate. For substitution give local variables labelled proofs at their substituted declarations with decorations. At a variable used with a final change of type, use the substituted declaration first, then the substituted change. External lookups weaken and are fixed by the substitution. Under a new binder add its new variable with the substituted declaration. The product and the three lambda premises therefore substitute in the same scope. Application commutes with instantiation. In rule 2 the given raw comparison remains true because the erased local substitution with τ applied to its images acts on both compared sides. In rule 3 substitution preserves both the outer frozen shape and ≤. Conversion uses substitution of ≈. This proves the result with the decoration obtained by literal substitution of decorations. In particular one may reduce a local declaration to a sorted labelled reduct. Use the new variable at the old type by conversion in the changed context and keep all later variables unchanged. For the later declarations transfer their sortings successively by the same substitution. One can equivalently present the local rules with sorted extensions and lookup in the whole valid telescope.

Next, if a typed labelled subject takes a step, a step of its decoration gives the new subject with the **same labelled assignment** and the old context. At a product or lambda move the domain reduction into the domain proof if needed, changing the extension as just proved. At the lambda this preserves the body and the saved field by identity substitution. Restore the old product assignment by ≈. A body step uses just its own induction. At a retained application the induction on either part keeps its assignment. The changed result B[a′/x] converts by ≈ to B[a/x] if a steps. In particular the rule 2 comparison is still between the old assigned types, and the argument copy in the result before any upgrade was the same labelled a.

At a contraction, invert the application and then the introduction of its live lambda. Any trailing conversions may be put back afterwards. The assignment used by the application and the introduction product are ≈-convertible, since rule 3 cannot be used at this live lambda. Injectivity gives the domain and codomain conversions. Give the argument its labelled binder type by ≈, substitute into the decorated body premise and convert the result to the old application type. This is the decorative contraction itself. Finally a trailing use of rule 3 can be repeated after the induction on the premise, since the frozen root has not changed. This proves the step assertion. Iterate for a path. No step is required merely because a term at a lookup is supplied by τ.

Induct now on the strongly normalizing decoration, allowing arbitrary proofs with that decoration and the required target validity. Calls may use any reduct of a proper subterm. Indeed decorative reduction is finitely branching up to fresh names. Order by maximum reduction length and then size. The maximum for a subterm is bounded by the parent's maximum by compatibility. A positive reduction strictly decreases the first coordinate. At fixed decoration strip trailing typing changes by induction on the proof. At conversion join the labelled reduct supplied by induction with the new type by confluence. Follow the path on the answer by erased R assignment reduction. At rule 3 use simulation along ≤ to obtain a reduct of the upgraded type with exactly the same erasure. Work with whole-context lookup, so weakening is admissible and no validity for an extra local context has to be inferred.

Lookups and axioms have exact R answers. At products first obtain the domain sorting at its literal sort, then use it to extend the target for the second sorting. At an application the returned function type is a labelled reduct Πx:A′.B′ of the chosen product. The erased supplied domain |A′|τ and returned argument assignment are ordinary convertible by the live premise or by rule 2. Join them, reduce the two assigned domains to this join, and apply in R. The result is the erasure with τ of B′[a/x], a labelled reduct of B[a/x]. The domain join may be an unrestricted β computation, with no occurrence of its result in this certificate for the return.

At either lambda first sort the annotation exactly. In the extension get the body typed at the supplied erasure of some B′ with B ⇒* B′. Follow this path in the **codomain premise** by the labelled step assertion. Its decoration comes from the saved field by decorative reductions. The induction thus applies there and gives the R sorting of |B′|τ at the original sort. Form the product with the original rule and introduce. Its labelled assignment is a reduct of the original introduction type. This proves the claim, including the distinction between the unrestricted domain comparisons at applications and the controlled return at a lambda.

### Scope of the example

In the second test use distinct external names x₁ and x₂ with the same image x. Choose the original free variables for the other images. Freeze the last application of f x₁ to g x₂. Rule 2 now accepts the comparison and the judgment has the exact supplied R sort. No assignment comparison needed identification at a live call. Simply allowing the same raw comparison at every live call would invalidate the step argument. For example, take external a,b:A with the same image, a neutral external family B at A → ★, and local z:B a. With the widened rule the live call (λu:B b.u) z would have labelled assignment B b. Its reduct z cannot have that assignment by lookup inversion and labelled normality. Here B can be supplied by a fresh variable. All the required formations work in ★.

## Fourth test. What can one copy do?

For x:ΠT:e.T and a = (λv:e.v) e, freeze both nodes of the inner redex and freeze the application x a. The assigned return before rule 3 is the frozen a. Upgrade its two bits and convert to e. This permission does not occur in the decorated subject. There a remains an inactive argument. The calculation works for any e:e with rule (e,e,e). In particular even when x is local its declaration need not identify the labels with which the operand will later occur in the assigned return.

There is a sharp limitation. Take an ordinary weak-head computation that goes on forever. A single live or frozen bit at each lambda and application gives only finitely many labelled copies of the starting term. Every labelled computation following a head prefix is deterministic until the next required bit is missing. Thus there is a **finite prefix** such that any labelling permitting the entire prefix permits the infinite sequence. Indeed take one step beyond the maximum length among the labellings that block, or zero if there are none. In particular this prefix cannot be supported by a terminating marked evaluation, even without typing or saved fields.

Ordinary typed examples exist. In [C018](../research/claims/C018.md#a-loop-with-a-visible-identity) take F = λT:★.T. The two head computations followed by contraction of F give a nonempty head path from each Tᵢ to Tᵢ₊₁. T₀ has R sort ★. The typing argument for h₀ uses only that F takes a term at ★ to a term at ★ in the indicated scope. Equivalently use the normal operator calculation of [the cofinal family](2026-12-14-cofinal-families.md#cofinal-families-allowing-cycles) with g(t) = t, and the head calculations for its parameters. No β cycle or fixed point is needed.

This is a failure for **realizing a chosen prefix**. It does not force every proof to request that prefix. To separate the two assertions, the following tests let each binder have several copies of its input.

## Fifth test. Distinct permissions at different uses of the bound variable

Fix a positive integer N. For each binder x in a product or lambda, give its variable N names x₀,…,xₙ₋₁, where the last subscript denotes N−1. All are bound together and have the one declared domain. There is one domain field, and it lies outside the scope of the N names. Replace every application by

    f ⟨a₀,…,aₙ₋₁⟩ .

Keep the two bits of test three, one per application node and one per lambda. Erasure merges the names in each group, drops the bits and keeps argument number zero at each application. Require **coherence** at every application, meaning all N arguments have the same erasure, before any external supply. Require this throughout the syntax. For an open body, compare erasures merging also the groups in its local context. Thus x₁ and x₂ can occupy two different argument positions in one vector, if present, even while still free in the body.

### Reduction and conversion

Contract a live pair by simultaneous substitution of aⱼ for xⱼ. Permit steps in the function, the two fields of a product, and the two fields of a lambda. **Do not step in any of the N arguments**, including number zero. Once supplied by contraction they can compute in their new positions. This restriction concerns only the auxiliary reduction. The R rule at the end still uses ordinary unrestricted reduction. Use conversion generated by these restricted steps, with no extra congruence in arguments.

Substitution of coherent vectors preserves coherence. Erasure commutes with such substitution by using the common erased argument, because the other N−1 names erase to the same variable. Every permitted contraction therefore erases to ordinary beta. No application loses coherence during a reduction since its argument vector is untouched until the application itself is consumed. This calculation includes all the locally bound names in an open expression.

A step still survives substitution. In particular a step under a binder substitutes under the whole group with all the new names fixed. The restricted reduction is confluent. To see this directly, take parallel steps only in the permitted fields. At a live redex permit contraction after a parallel step in its body, with **the original arguments**. For parallel substitution into a step one needs just the same fixed substitution on both sides. This follows by induction, since the vector in any surviving application receives the same substitution on both sides. The triangle property now works as in test three, leaving the entire vector untouched in the development of an uncontracted application. At a root already contracted in a parallel step, transport the remaining parallel step of its body to the substituted body by this fixed substitution. There is no argument step to reconcile. As before, products are injective. This proof would fail if one were allowed to advance just a single component of an argument vector.

### Typing and inference

Use the rules of test three with the whole group for local extensions, requiring the one domain sorting. At an application use a proof for **each** argument. All must have the domain type of the product at a live application. At a frozen application each assigned type merely has to pass the erased supplied comparison. The return in either case uses the whole vector by simultaneous substitution. In rule 3 keep the same indices and allow only changes from frozen to live. In external lookups τ still acts on ordinary names, without modifying the local groups.

Use the corresponding decorated syntax, including all N argument decorations. A decorative contraction plugs the whole decorated vector. Prohibit reductions inside the vector before its consumption. Allow them in the saved codomain as well as the permitted fields. Erasures for coherence refer only to the subjects, ignoring all saved fields.

Require that from the chosen decoration one **cannot continue forever** by interleaving decorative reductions and descent to any immediate subterm. Include all arguments and the saved fields in this descent. This is stronger than termination of decorative reduction alone, because the latter stops at every argument position. The conclusion of test three holds with this new reduction.

Here are the changes to the proof. The substitution in a local group must now consist of labelled proofs of a coherent vector at its one substituted declaration. All declarations further on substitute using this vector. Rule 3 survives with the same indices. An identity substitution on a group has coherent images, so the change of local declaration works as before. At an actual contraction the proofs of all the arguments supply exactly such a substitution after converting at the common labelled domain. No argument reduction case is needed at a retained application. At a reduction in the function the assigned product is unchanged. Thus the proof of labelled subject reduction with decorations still works.

Use induction along the stated well-founded relation. At an application use the R answer for the **zeroth** argument, joining assigned domains after erasure. All argument erasures are equal, so the instantiated product gives exactly the erasure of the vector return, with the codomain reduced by the inference on the function. In particular that labelled codomain path still works after the simultaneous substitution. At a lambda or product extend the R context by **one** actual variable at the recovered domain and interpret every name in the group by that same variable. The saved codomain argument now follows by a proper subterm step and finitely many decorative reductions, as allowed. The other induction cases are unchanged.

### A finite syntactic sufficient condition

Call an argument at index zero passive here if in its **entire decoration**, including all its own nested vectors and saved fields, it contains no live bit and no free occurrence of a variable of positive index in a local group. The following two conditions suffice.

* Every vector has a passive argument at zero.
* In the decorated body of every live lambda each of its own positive-index names has at most one occurrence. Count inside annotations and all the saved fields of that body. The lambda's own saved codomain and its own annotation need no such bound since they are dropped at contraction.

These conditions pass to a subterm, keeping the inherited group indices. At a contraction only a passive argument may be copied. A passive subexpression under the contracted binder could contain its index zero but none of its positive indices, so it stays passive. No count of an enclosing binder's positive name can increase. At a surviving lambda inside the body, weakening the substituted expressions does not supply any of its own bound names. The conditions are therefore preserved by every decorative step. Count all live bits in the whole decoration first and size second. A contraction strictly decreases the first measure since it consumes the two live bits and each nonpassive argument is used at most once. A subterm decreases the pair lexicographically. This proves the required accessibility. It also works without decorations on raw syntax.

### A small typed example

In ★ take N = 3 and a live outer application with live operator λp:(★ → ★).b. In b use a live application of p₂ to the vector with components

    p₀ ⟨★,★,★⟩       p₁ ⟨★,★,★⟩       p₀ ⟨★,★,★⟩ .

Make only the middle of these three applications live. Supply the outer operator with a frozen identity λv:★.v₀ followed by two live identities λv:★.v₁ as its three arguments. The three have the one type ★ → ★ and all hidden codomains are ★. Thus the term has labelled sort ★ and meets both syntactic conditions. It erases to (λp:★ → ★.p (p ★)) (λv:★.v). It first supplies the two live identities, then selects the middle argument and finally returns ★. Using the very same index for both computational uses of p would lose this linearity check, even though the erased computation is unchanged.

## Sixth test. Support any finite β computation

The restriction on argument steps in test five is unnecessary if **all copies of the step agree before taking it**. One can then support any prescribed finite β computation on a raw term. The construction also supplies a termination proof, including for terms with other infinite computations. We give the precise scope because a transfer of *dependent typings* through this construction would be much stronger.

### Synchronous steps

Keep positive fixed N, the groups of variables, coherence before τ, and all the typing rules of test five. Specify a contraction by an address on the **erasure**, distinguishing function, argument, binder domain and binder body. Do the contraction at all its occurrences. Thus going to an argument descends into all N arguments in parallel at that point. Require live pairs at every selected occurrence. At each pair use its own body with its own indices, and its own vector of arguments. All results erase to the same ordinary contractum wherever the inputs were copies of one expression. Use the equivalence generated by these steps for conversion.

Here are the relevant reduction facts.

1. A step commutes with coherent substitution, since existing pairs keep their bits and each address still exists. Conversely if all members of a vector take a step at the same address, then instantiating an arbitrary body with the new vector gives a reduct of its instantiation with the old vector. Contract at all occurrences of the name group. At a single occurrence in the erasure all its representatives are supplied terms that can take that very step, possibly at different indices. Different occurrences in the erasure are disjoint. The result can take zero steps when the group was unused.
2. The relation is confluent, including all the labels and index choices. For detail take two parallel schedules on one erasure, each selecting a set of β positions, with nesting allowed, all live on all their representatives. Do the selected contractions inside out. Each schedule is a finite sequence of synchronous steps, because contracting in a strict part preserves the pair at a selected ancestor. The union is also a permitted schedule. Its result can be reached from the result of either schedule by a residual schedule depending **only on the erased tree and the two position sets**.
3. To verify the last assertion, compare a subset with its union. Where the union omits the root, use induction in the children. At an argument all N children then receive identical residual addresses. Where the union contracts the root but the subset does not, also contract the root after doing the remaining child work. Where both contract it, use the residual schedule in the body and, at each surviving substituted variable, the one for the argument. More precisely start with the body's schedule after the subset and insert the argument schedule at **each occurrence before doing the body's residual steps**. These inserted addresses are again independent of the indices used at those variables. They are live at every representative. Doing them first and then doing the body schedule gives exactly the union result by fact 1, including copying or erasing any inserted work by a later contraction. Annotations discarded by both require no residual. These cases prove the assertion and the parallel diamond. Products are still injective for the resulting conversion.
4. Activation of further bits as in rule 3 still simulates each such step. At every selected occurrence the pair was already live. Coherent simultaneous substitution preserves the bit comparison. The domain and argument paths in the application inference use fact 1.

The inference claim of test five holds for this version too. For the accessibility hypothesis on the decoration one may now simply use strong normalization under **unrestricted locations** of live contractions, even in individual argument components and in saved fields. This larger relation ignores coherence. Forgetting coherence here is just for the termination proof. In the labelled subject-reduction argument there is a new case of a synchronous step in a vector. Step each of its argument proofs at the indicated address. The new vector remains coherent. The assigned return before any upgrade changes by a permitted path by fact 1. Convert it back. Each of these simultaneous steps is realized by finitely many individual contractions of the decoration, so the induction in test three applies. The other cases of the proof are unchanged.

### An independent simple typing for termination

Use an atom o and N-argument simple function types [s₀,…,sₙ₋₁] → t, requiring s₀ = o. Assign o to the zeroth variable of each bound group and to the ungrouped free names. Type the other variables individually. A live application uses exactly the simple function and inputs displayed. A live lambda gets that function type from the body's simple typing under the group. Sorts, products, frozen lambdas and frozen applications give o, requiring simple typings of their parts, with any choice of permitted simple types for new bound groups. In all cases the annotations and any saved fields must also have simple typings. The saved field under a lambda can use its own types for that binder's group. Neither that field nor the domain is supplied a value by a contraction of the lambda. This is solely a termination check. It imposes no simple interpretation on a dependent product that is used as an assignment in the labelled proof.

These rules imply strong normalization for the larger relation. Here is the reducibility argument. At o take the strongly normalizing decorations. At a function type take strongly normalizing decorations sending all tuples of reducible arguments to reducible results by live application. At each type reducibility is preserved by one step, and a term other than a live lambda with all immediate reducts reducible is reducible. Prove both by induction on type. For the latter at an arrow, the term is strongly normalizing by the premise. For its application to reducible arguments use induction on their total maximum lengths. A step in the function uses the premise, a step in an argument uses that induction, and no step consumes the root. Apply the latter property at the result type. In particular variables are reducible at any assigned simple type.

Now substitute reducible images in a simple typing. The constructors returning o use strong normalization of their parts under fresh variables. The live application uses the definition. At a live lambda the annotation, saved field and body are strongly normalizing by the smaller typings, using fresh variables where necessary. With any tuple of reducible inputs the direct contractum is reducible by the body induction. The application itself is reducible by the preceding closure applied at the result type. Indeed for steps in the lambda's fields or the inputs, induct on the sum of the maximum lengths of these fields and inputs. The new direct contractum is a reduct of the old one, by substitution and reducing all copies of changed arguments, or unchanged for discarded fields. Thus it remains reducible. This proves the substitution assertion and hence the claim by using variables.

### A finite path lifting theorem for raw syntax

**Theorem.** For any finite ordinary β path from M to R, with no typing hypothesis, there are a finite N and a coherent elaboration of M which takes those exact steps synchronously and ends at the canonical elaboration of R. The canonical elaboration freezes every bit, uses only index zero and puts the same copy in every argument slot. All elaborations on this path have simple typing at o without saved fields. Steps in arguments, under binders and in annotations are allowed.

The same construction works with an arbitrary already simply typed coherent endpoint, allowing enlargement of N as follows. Pad each argument vector by copies of its zeroth component after padding its parts. At each binder add unused names. Extend every arrow in the simple typing recursively with new input types o. This preserves simple typing since the zeroth component of a live application always has type o. At a frozen application a repetition can keep any component type. It commutes with instantiation of padded bodies by padded vectors, because a padded body never uses the extra slots of its old binders. Padding also takes every old synchronous path to the same path, since all extra arguments repeat an existing component. In particular it takes canonical elaborations to canonical ones.

Go backwards one step. First consider the one selected occurrence

    (λx:A.b) a  →  b[a/x] .

In the given elaboration of the right side, mark the subexpressions that came from a at the free occurrences of x in b. The raw address identifies them even in the presence of other identical syntax. Follow **all** representatives of each such address, including every component of intervening vectors. Each marked expression has a simple type, and erases to the appropriate weakening of a. It is independent of the intervening binders, also with indices, since otherwise its erasure would contain their names.

Before reconstructing the pair, enlarge N enough for a different positive index j for each marked expression. Decide this from the **old**, unpadded tree. Give new copies introduced by padding the same choices as the zeroth expressions they copy. More explicitly, replace each old marked expression by xⱼ and pad all the old constructors around these holes, copying the holes with their chosen indices. This gives the new body. Put the padded marked expressions, with weakenings removed, into the selected slots of the input. At all other slots use canonical a. Use canonical A as annotation. Both new bits are live.

Choose the simple type of xⱼ to be that of its padded argument, and o at unused indices. All old simple typings in the body go through because each hole has its former simple type after padding. In particular a zeroth component at a live application which is itself a hole must retain type o there. Canonical expressions have type o in these contexts because they use the zeroth variables. If a or A uses an enclosing binder, the new canonical syntax refers to that binder by its zeroth name. This does not change the erasure. Coherence holds because each old component representing part of b still represents that part after the replacements. The new application has the old simple result type after padding and contracts exactly to the padded old term.

For an address with several representatives do this at all of them, with one sufficiently large new N and independent choices per new binder. Other copies added by padding are literal repetitions with the same choices. Existing group indices, including positive indices used inside an argument, retain their assigned simple types after padding. This completes the backwards induction. No bound on the width needed as a function of the size of the source typing is asserted.

The infinite computation of test four therefore admits every finite prefix in this new calculus with simple termination evidence. This statement concerns the **raw elaboration** only. In particular the proof assigns simple types at the fresh variable uses by inspecting the corresponding copies of the actual argument. It cannot infer a common **dependent assignment** to those copies, or the typing of the lambda's saved field.

## Seventh test. Recover every R proof without activating the subject

The exact lifting problem has a simple base case. Allow two conclusions, strong and weak. Both will imply the R conclusion of test five under its hypotheses. The stronger conclusion can also be used where a redex might be contracted in function position. The difference is in the allowed typing rules. It is independent of termination.

Use test six, with its synchronous computation. Call a term canonical as in the last theorem, using index zero also for any open local group. Denote the canonical form of raw m by m°. Use an ordinary local telescope by replacing each of its declarations D by D° with the corresponding group. All terms are scoped as before. The following comparison on labelled assignments will be useful.

### Comparing possible replies

Say T precedes V if for every coherent simultaneous substitution ρ on the local groups and every Tρ ⇒* L there is Vρ ⇒* K with

    |L|τ ↠ |K|τ .

Here ρ can use arbitrary labelled expressions in further groups with external names unchanged. Keep the same external supply τ and merge local groups when taking bars. Substitutions need no typing. The comparison is reflexive and transitive, and preserved by simultaneous substitution, by composition. The bit increase T ≤ V implies it by step simulation. The same holds for ≈ by confluence after substitution. **Enlarging the final erased answer by an expansion would give the wrong direction.**

For raw ordinary T,V we have

    T° precedes V°    iff    Tτ ↠ Vτ .

The forward implication follows at the identity substitution, since the two canonical terms admit no labelled steps.

To prove it, take a reduction of T°ρ. Every contraction is within a term inserted for a variable. No original application or lambda is live. A reduction wholly within a supplied image cannot change a surrounding frozen constructor. Each surviving image is a reduct of the corresponding index-zero component of ρ. This includes reductions beneath binders. At a synchronized address within a weakened image, the step on that image before weakening is recovered at the same address.

For each variable use confluence to take a common labelled reduct of all its index-zero image reducts, retaining the initial image if none was used. Weakenings of these reducts are used under binders. Thus the supplied erased answer reduces to Tτ with these common supplied erased values. Apply the same raw path Tτ ↠ Vτ at those values. The substitution here acts only on locals, which are disjoint from the variables of Θ. The resulting term is the erasure of a labelled reduct of V°ρ. Indeed all copies of a variable here come from index zero. At each occurrence in the erasure reduce the inserted image to its chosen common reduct, following the identical addresses throughout the repeated vector positions. This proves the comparison. This argument is also valid for N = 1.

### Two kinds of conclusion

Use the following precise modification. All axioms and lookups are strong. The strong rules for a product and either lambda require **weak** component sortings. The live lambda needs a strong body premise and the frozen lambda only a weak one. Live application takes two kinds of strong premises, the function and each argument. Frozen application takes weak premises using the erased comparison as before. Both applications give strong conclusions. Keep ≈-conversion at either strength. Pass from strong to weak. In the weak conclusion permit passage to any assigned type later in the comparison just defined. At a frozen application or frozen lambda one may also use the original bit increase of test three at strong strength.

The inference theorem still holds. In the auxiliary syntax one can work throughout in a telescope of local groups with arbitrary well-scoped declarations and lookup, requiring sortings only at the actual introduction and formation rules. The R theorem still requires the interpreted telescope to be R-valid. Substitute strong proofs for the variable groups in the substitution lemma for **both** kinds of judgment. Comparisons persist by composition. For a change of declaration along ⇒* the new variables have the old assignments **strongly**, by ≈. At a live contraction one needs inversion of the strong function proof, which still gives the introduction product up to ≈. The strong argument proofs then apply to the strong body proof. In the remaining cases the two kinds of subject reduction follow together, in particular retaining changes in a weak conclusion after a step in its premise. The decorated computation is unchanged.

In the R inference proof for the new rule let L be the labelled answer returned from its premise. Use the comparison at the identity ρ. The resulting ordinary path from |L|τ changes only the R assignment, and the target |K|τ comes with exactly the labelled reduction required from the new request. All other induction steps need the same R answers as before, regardless of which strength gave the premise.

Consequently **every R proof** has a weak canonical proof with completely frozen decoration. Use either the canonical telescope for all declarations, or initial external names interpreted by themselves at their exact ordinary declarations, with canonical lookups. Induct on R. Use each local name at index zero. All N copies of each argument may be identical. Canonical formation commutes with substitution by these vectors. A reduction of the assignment uses the preceding comparison. Lambda introductions and applications are frozen and hence allow the weak premises. The extra saved fields are canonical too, by induction on the component sortings. Inverting product sorting through R reductions supplies both at the original sorts. The decoration is simply typable at o using only o for every bound name.

**What this does not do.** For x at a reduced declaration in the interpreted telescope there is in general no reverse comparison to a canonical earlier declaration. For example in ★ the canonical requests ★ and (λt:★.★) ★ admit no labelled step. The former cannot precede the latter, although the latter precedes the former. The application in the latter would have to be activated. That is where the finite-path theorem and the dependent typing of its output have to meet.

## Eighth test. The index in a dependent return

Even a simply typed elaboration reaching a canonical answer can make a wrong choice in **one variable occurrence of a normal annotation**. Work with e:e and (e,e,e). With N = 2 write

    H   = ΠX:e.Πu:X.X                 i   = λX:e.λu:X.u
    H°  = ΠX:e.Πu:X₀.X₀                H′  = ΠX:e.Πu:X₀.X₁
    i°  = λX:e.λu:X₀.u₀  frozen       i⁺  = λX:e.λu:X₀.u₀  live .

Both bits in i⁺ are live. Take the term

    (λy:H′. y₁ ⟨e,e⟩ ⟨e,e⟩) ⟨i°,i⁺⟩

with all three applications and the outer lambda live. It computes to e in three steps. Write r = [o,o] → o. Give y₁ and i⁺ simple type [o,o] → r, and all other variables o. All clauses of the raw simple test hold, including the type o for i°. The erasure has ordinary sort e and even R sort e. The annotation H′ is strongly formable, and the body has strong sort e in its indicated group, because both entries for X are e.

There is **no weak proof of the whole displayed elaboration at any assignment**. Finishing weak comparisons and conversions can be stripped. The live application needs a strong product for its live lambda and a strong proof of i⁺ at its domain. The former domain must be ≈ H′ by strong inversion and product injectivity. In the latter proof both live lambdas require strong bodies. Lookup gives u₀ assignment X₀ up to ≈. Thus i⁺ can only have assignments ≈ H°. None of these three subjects has a frozen root at which the strong bit increase could intervene. By confluence H′ and H° are inequivalent, since both are irreducible and the bound indices in their returns differ. The obstruction survives arbitrary surrounding weakenings.

With the **single** change H′ to H°, the same trace has a strong typing at e. Use both versions of i at H°, saving X₀ and Πu:X₀.X₀ in their lambda introductions, and e at the outer introduction. All the saved fields have simple typing as well. The example defeats an arbitrary choice of indices. It gives no obstruction to existence of a good choice.

### What would suffice for the original question

* In [C068, test 2](../research/claims/C068.md#the-two-restricted-tests) take the given R proof I:e and step I → J = t[a/x]. Suppose there exists a weak proof of M:e with a strongly normalizing decoration, and M ⇒* M′ with |M|τ = I and J ↠ |M′|τ. In particular the step from M has to be available before erasing permissions and supplying τ whenever the path is nonempty. That endpoint has R sort e, by labelled subject reduction and inference. In detail, step the labelled derivation with τ fixed and take its interpretation at the end. The endpoint decoration is still strongly normalizing. The path from W through Πu:e.J can follow the return to this endpoint. Hence g e has this assignment, and λd:e.g e has an R typing. Such certificates for all these inputs would suffice for EP. With external names for Γ acting by identity, test six gives a simply typed raw lift of the step, and test seven gives a frozen typed proof of I. Neither proves that **one** certificate meets both conditions.
* In [C089](../research/claims/C089.md#tests), for a normal sorted E and the given normal supply, a weak terminating proof at e interpreting to a reduct of E(σ) likewise suffices. The supplied R assignments need only be convertible to the requested declarations, so they cannot in general be used as those declarations in strong lookup. The test on the closed prefix still allows an arbitrarily long local suffix. Nothing here bounds it or proves the transport of its dependent domains.
* For [the two-branch head test](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation), any such proof at an ordinary sort of a ready term supporting the path to its first product excludes persistence. Indeed the product then has an R sort, contradicting the trace condition for persistence. The same works for a reached product reduct or at any reached child that is itself persistent. Merely obtaining an R sort at an initial application does not give this conclusion.

### Scope of the formal check

The following input checks the merge of the newest group into one ordinary binder and the R rule at a frozen call. In the statements B is raw syntax in which **all N newest positions still exist**, N = n + 1. Deeper bound groups in B have already been merged. The older positions go through τ, and equality of the supplied images of the arguments suffices. In `frozen`, B represents the returned codomain after inference on the function. The variable check concerns ordinary D at distinct indices before any merging. The labelled calculus, confluence, inference and path lifting above are ordinary proof arguments only.

```lean
import FrontierResearch.MarkedEP

namespace FrontierResearch.Copies
open Tm Regular Uniqueness
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
    {A C X Y B f L : Tm S} {n : Nat} {τ a : Nat → Tm S}

def merge (n : Nat) (τ : Nat → Tm S) (i : Nat) : Tm S :=
  if i < n+1 then var 0 else (τ (i - (n+1))).ren Nat.succ

def put (n : Nat) (a : Nat → Tm S) (i : Nat) : Tm S :=
  if i < n+1 then a i else var (i - (n+1))

theorem commute (B : Tm S)
    (same : ∀ i, i < n+1 → (a i).sub τ = (a 0).sub τ) :
    (B.sub (merge n τ)).inst ((a 0).sub τ) = (B.sub (put n a)).sub τ := by
  rw [inst,sub_sub,sub_sub]
  congr 1
  funext i
  unfold merge put
  split
  · rename_i h
    exact (same i h).symm
  · exact inst_ren_succ _ _

theorem frozen (same : ∀ i, i < n+1 → (a i).sub τ = (a 0).sub τ)
    (cf : R P Γ f (pi X (B.sub (merge n τ))))
    (ca : R P Γ ((a 0).sub τ) Y)
    (l : Red A X) (r : Red C Y) (v : Conv A C) :
    R P Γ (app f ((a 0).sub τ)) ((B.sub (put n a)).sub τ) := by
  rw [← commute B same]
  obtain ⟨_,p,q⟩ := Conv.join (Conv.trans (.symm (.red l)) (v.trans (.red r)))
  exact .app (.reduce rfl cf (.pi p .refl)) (.reduce rfl ca q)

theorem atIndex {i j k : Nat} (l : Lookup Γ i (var j))
    (d : D P Γ (var i) (var k)) : j = k := by
  have vr {p : Nat} {t : Tm S} (g : Red (var p) t) : t = var p := by
    generalize z : var p = w at g
    rw [← z]
    induction g with
    | refl => exact z.symm
    | trans _ _ i m => exact m (i z).symm
    | _ => cases z
  cases view d with
  | varAt b c =>
    rw [lookupEq b l] at c
    obtain ⟨_,p,q⟩ := c.join
    exact Tm.var.inj ((vr p).symm.trans (vr q))

#print axioms commute
#print axioms frozen
#print axioms atIndex
end FrontierResearch.Copies
```

Lean 4.33.1, from `formal` with `LEAN_NUM_THREADS=1 lake env lean --stdin` on local base `64a6e82b4df6baa34568d275afd121d3a373c5a2`. All three axiom reports contained just `propext` and `Quot.sound`. Independent read-only review of tests one to six and then seven to eight led to the explicit padding convention for frozen applications, clarification of the C068 path and the stronger comparison for canonical terms.

**Open.** Historical expansion postponement remains open. The printed rule is separately refuted. Can the finite computation and the dependent assignment be chosen jointly, in particular at uses of one argument requiring different computations inside its assigned codomain? The new freedom to choose indices solves the raw finite trace problem, while a forced equality in an ordinary application reappears at the interface of two strong proofs.
