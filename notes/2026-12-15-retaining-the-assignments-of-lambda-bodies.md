# Retaining the assignments of lambda bodies

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7742646821) · [Problem](../research/problem.md)

**Results.** The [numbered proof system](#sixth-test-charge-the-supplying-application-instead) proves historical postponement for its inputs in every PTS without normalization. [One normal supply](#seventh-test-a-conflict-forced-by-one-supplied-expression) cannot have such a proof at its literal instance. Even [allowing inactive applications](#eighth-test-allow-arbitrary-comparison-at-an-application-that-need-not-compute) can fail to support a requested contraction with an actual dependent result. The controls have direct R typings. Historical EP remains **open**.

## Plan before investigation

At a lambda requiring b:B keep B as syntax with the body, as in [C017](../research/claims/C017.md). Try measuring just the nesting of these assignments. In the [previous result](2026-12-15-lambdas-in-assignment-comparisons.md) a redex could be forbidden by the **body** of a lambda which it changes. Can permission depend instead on what it changes in the **assignment**? First test coherent decorations, then the mismatch when copies have different decorations. Test actual dependent codomains in [C068](../research/claims/C068.md), [C089](../research/claims/C089.md), [C106](../research/claims/C106.md) and the [two probes](2026-12-15-conversions-needed-by-the-probes.md). Keep the [paired-binder boundary](2026-12-14-head-test-limit.md). Seek a general argument, and pivot after at most eight unsuccessful tests.

## First test. An unrestricted bound fails

Start by decorating every introduction with its assigned codomain B in the body scope, itself decorated. The remaining syntax is structural. At beta substitute in the decorated body and discard the consumed lambda's extra field, allowing steps under all fields. Ordinary proofs with these decorations persist under reduction, even at a change of the extra field. See the [decoration proof](2026-12-15-definitions-before-their-uses.md#simulation).

If there is a finite bound on the nesting of the extra fields over all reachable expressions, this suffices for inference of an R assignment below the given one, assuming an R-valid context. Induct lexicographically on the bound, the written size and the proof height for final conversions and weakenings. At a lambda infer the body assignment V below B. Reduce the stored B to a decoration of V. Its bound drops strictly since the reduction can be performed inside that field. Thus the sorting is recovered exactly by induction at the literal sort. All other premises on written subterms use the same bound and smaller size. At application join only the domain of the inferred product with the inferred argument assignment, leaving the codomain unchanged. Conversion uses confluence. These are the steps of [C017](../research/claims/C017.md).

This already asks too much by [C018](../research/claims/C018.md). Every decorated identity at the loop type has a stored codomain convertible to the next frame. Reduce it there and find a fresh identity with the same property in that field. The successive jumps of C018 can all be performed inside the preceding fields, giving unbounded nesting. Retaining only a cofinal set of possible reductions of **each** field still has this problem. Once exposed, the identity sits in an argument of a rigid head in the codomain of a product. Every further reduct keeps it with the same conversion class of its domain. This is a failure of the criterion on a direct R proof.

## Second test. Put the bound on comparisons

First take a literal extra field B on each lambda, the assignment of its body before any conversion of the lambda itself. All terms in derivations, including declarations, assignments and arguments, now carry such fields. Use ordinary rules on this syntax, with the indicated field required at introduction. In conversion use only comparisons by permitted beta steps in this syntax, including inside the fields. Thus these particular comparisons have to agree also on surviving fields up to permitted conversion. Erase the extra fields to read an ordinary judgment.

A simple permission for a contraction (λx:A.b) a requires that x have no free occurrence **beneath an extra field in b**, counting occurrences in all parts of the syntax there. The consumed lambda's own extra field does not matter. Substitution for other free names cannot put x under such a field by freshness. Permitted reduction cannot increase the set of free names under extra fields. At a root this is the permission itself and free-variable nonincrease, and at an enclosing field use the latter. As in the [parallel proof](2026-12-15-conversions-needed-by-the-probes.md#first-test-keep-a-supply-of-comparison-steps) this gives confluence and product injectivity.

Every permitted step preserves the typing at the old assignment, by the ordinary argument on decorated syntax. At a change of B, use induction on its sort proof, convert the body at the resulting B′, introduce and convert back to the original sorted product. Substitution at the root is ordinary substitution on the enlarged syntax. Correctness of types and the other cases are as in [test four of the previous proof](2026-12-15-lambdas-in-assignment-comparisons.md#fourth-test-historical-postponement-for-these-comparisons). A permitted beta step never increases the maximum nesting of extra fields. Indeed substitutions in b go only into positions not under an extra field. Under the other constructors use monotonicity of maximum and successor.

Thus the preceding induction works **without a normalization assumption**. More precisely, inference in the erased R-valid context gives an R assignment |V| with a permitted path T ↝* V from the decorated assignment T. Use confluence on decorated terms at conversion, and the permitted product projection and domain join at application. At the abstraction the inferred path B ↝* V is exactly what one needs to invoke subject reduction in the extra field. The smaller bound there supplies |V| at the original formation sort. Validity and the final expansion follow by applying the assertion to the declarations in order and to the sorted request, as in the previous proof. This is historical postponement for these coherent proofs. Arbitrary reductions of the erased assignments need not have decorated lifts with this permission.

## Third test. Let two assignments share just their parameters

There is a problem in asking copies of a lambda to carry the same assignment through comparisons. Even a closed body can have typings at different literal sorts in a nonfunctional table. A first idea is to write the **set of names** used by B, while leaving B itself in the proof. Substitution into a set by taking free variables of each actual is easy. It fails to commute with reducing the actual. For instance if a name is replaced by (λz:e.e) y, the inserted set contains y. If one reduces before replacing, the set is empty. Freely deleting names from sets on a surviving lambda would require justifying the deletion in its introduction.

Instead let a lambda carry a finite list K of arbitrary terms in its body scope. These are ordinary substitutable syntax with the same decorations, with compatible reduction everywhere in the list. The list may be empty. It is erased as a whole. We say B can be represented using K if

    B ≈ P[K₁/v₁,…,Kₙ/vₙ]

for some expression P having no free names except the placeholders v₁,…,vₙ. The bound name x of the lambda is **not** an extra allowed name in P. It can be included among the Kᵢ. No typing of P or of the entries in isolation is required. For now take ≈ to be the permitted conversion defined next. This representation persists under simultaneous substitution for the surrounding variables, including x when used in a body. It also persists if the Kᵢ reduce, by congruence. It lets us compare two surviving lambdas without ever comparing their choices of P.

### Permissions

Compute fv counting the lists too. Use L on variables, sorts and applications as [before](2026-12-15-lambdas-in-assignment-comparisons.md#first-test-which-occurrences-are-protected). Define

    close(x,A,S) = (S ∖ {x}) ∪ (if x ∈ S then fv(A) else ∅)
    L(Πx:A.B) = L(A) ∪ close(x,A,L(B))
    L(λᴷx:A.b) = L(A) ∪ close(x,A,L(b) ∪ fv(K)) .

Here fv(K) is the union over its entries. This time dependence through an intervening binder counts even if a list uses only that binder. Permit (λᴷx:A.b) a when x ∉ L(b), irrespective of K on this **consumed** lambda. Use compatible reduction ↝, including in the list entries, and its conversion ≈. These definitions do not use representation or typing.

The support calculation is unchanged. Under substitution σ, L of the result is contained in the union of fv(σy) for y in the original L and L(σy) for y in the original fv. The new list contribution follows by the free-variable substitution formula, and fresh binders still cannot enter the images. At a permitted root step this inclusion gives nonincrease of L. In particular every contribution of L of the supplied term was already present at the argument. Inside the list use nonincrease of fv. Hence both closure properties hold and the parallel argument gives confluence. Parallel substitution acts on each list component and a root contraction drops the consumed list. The proof works at length zero too.

Use ordinary typing Dₖ on this syntax with comparison ≈. At introduction require representation of the actual assignment B of the body by the written K in addition to the ordinary premises. This is a restriction on annotated proofs. Weakening, substitution, correctness of types and subject reduction for permitted steps follow as in test two. In particular a list step leaves the ordinary premises unchanged, since representation persists. A step of the body keeps B and its representation.

## Fourth test. The assignment can be reduced all the way to the reply

A bound on the nesting of lists alone no longer works. A closed B can have an empty list and still contain arbitrary lambdas. Instead use a statement C(Γ,B,q) about the sorting of the actual B chosen in an introduction. All terms inside Γ and B still have their lists. Let | | erase them recursively. On **plain** syntax use raw R° with lookup and axioms without validity premises, the usual application, product, abstraction with formation and unrestricted ordinary assignment reduction. We use [thinning and restoration](2026-12-15-lambdas-in-assignment-comparisons.md#second-test-remove-local-validity-from-the-bookkeeping) for these plain proofs. An admissible map ρ from Γ to Δ injects the names and takes declarations to assignments comparing by ≈ in the decorated syntax. Use all scoped raw telescopes. Define

    C(Γ,B,q)   iff   for every admissible ρ into Δ and every Bρ ↝* V,
                                  |Δ| ⊢R° |V| : q .

It persists by composition at admissible maps and by prefixing paths at a reduct of B. It is **not** required to persist at a convertible replacement of B.

Use a judgment J on decorated terms with lookup, axioms, formation and application, allowing any ≈ change of assignment without a sorting premise. At a lambda require

    Γ ⊢J A:p       Γ,x:A ⊢J b:B       C(Γ,x:A,B,q)
    Ru(p,q,s)      B represented using K
    -------------------------------------------------
              Γ ⊢J λᴷx:A.b : Πx:A.B .

All expressions are scoped. J transports along admissible maps by induction, using conversion at lookup, composition at C and substitution in the representation.

### Dropping a name

Write Γ = Γ₀,z:D,Γ₁. Let σ replace z by an actual a in Γ₀, fixing other names. Use Γ′ = Γ₀,Γ₁σ. If z is absent from the closure of fv(B) under the free names of declarations in Γ then

    C(Γ,B,q) implies C(Γ′,Bσ,q).

For an admissible map out of Γ′ keep the images on that closure and append fresh stand-ins for the other names of Γ in order with the old declarations renamed accordingly. This is an admissible map of Γ into an extension by a suffix. B has exactly the intended image. Apply C at the requested reduct, then thin the ordinary R° proof of its erasure to the original prefix. This uses no hypothesis on the typing of a.

In the actual use suppose z is outside the analogous closure for fv(K) and B represented using K. By confluence take

    B ↝* B₀        P[K₁/v₁,…,Kₙ/vₙ] ↝* B₀ .

Then fv(B₀) ⊆ fv(K). Use persistence at B₀ and the preceding transfer, obtaining C at B₀σ. The J body assignment can change to B₀σ, with the same representation using Kσ. Thus no transfer of a sorting along an arbitrary expansion was used.

### The two J lemmas

If Γ ⊢J m:T, Γ₀ ⊢J a:D and z avoids the closure of L(m) under declarations, then Γ′ ⊢J mσ:Tσ. Induct on the J proof. At a variable use its new declaration or the weakened actual. Application and conversion use the substitution identities. In both binder cases close ensures the two inductions are available in their correct contexts. At the lambda, in its body scope, it also ensures the avoidance needed for fv(K). Use the preceding B₀ calculation. Convert the substituted body to B₀σ, use the new C, introduce and convert the assigned product back. This permits **direct occurrences of z as the head of the lambda body**. At a permitted root the suffix is empty, so only the original permission is needed.

J persists at the same assignment under ↝*. For a root redex strip conversions on the function, project the comparison of products, convert the actual to the written domain, use substitution and convert back. At an argument step the result types compare by congruence. At a binder domain change transport the body and C to the new declaration and use induction on the old domain proof. At a lambda body step retain B and C and at a list step retain even the body proof, using persistence of representation. All other positions and final conversions follow by induction and replay.

### Inference

If Γ ⊢J m:T then for some T ↝* V,

    |Γ| ⊢R° |m| : |V| .

Induct on J. Use exact lookup and axioms, and inference at literal sorts at formation. At an application the function answer has a product assignment below the original product. Join the domain with the argument's answer by decorated confluence. Erase the two reductions to reduce the plain assignments as needed, **without changing the codomain**. Apply. Decorated substitution gives the requested path on the resulting assignment because the argument is the actual term itself. At conversion join the old answer with the new request and erase the reduction from the old answer.

At a lambda infer the exact domain sorting and a body answer |V| for B ↝* V. Use C at the identity map to obtain the exact sorting of |V| at q. Form and introduce at |Πx:A.V|. In particular inference only uses C for a reduction of the assigned type **already obtained from the proof of the body**.

### Entry from ordinary decorated proofs

Induct on Dₖ to obtain J at the same judgment. Use the corresponding rules except at introduction. At that rule the earlier formation proof gives J sortings of A and B at the required inputs p,q by induction on the formation premises. Strip any final conversions or weakenings there as in the previous proof. To obtain C, transport the J sorting of B to the requested scope, use J reduction there and infer at the literal sort q. This precedes any use of inference on the current introduction. Thus the argument has no recursive appeal from C to J.

Restore R validity on the erased contexts in order, using the result at each declaration sorting. For a nonliteral request use Dₖ correctness followed by inference on the sorting of that request. A literal sort admits no change on the inferred path. This proves **historical postponement for every Dₖ proof**, after erasure. Independent permitted reductions in declarations, subject and request work as well by transport, J reduction, inference and confluence. The conclusion needs only ordinary R. The raw proof used unrestricted assignment reduction in that judgment.

## Fifth test. A control and a broader representation

Consider the [previous excluded supply](2026-12-15-lambdas-in-assignment-comparisons.md#a-boundary-even-with-a-normal-source-and-closed-prefix). In ★ use

    A = e → e                         K = A → e
    i = λs:e.s                        T(u) = Πk:K.k (λh:e.u h)
    f = λu:A.T(u)                     N = Πk:K.k (λh:e.h) .

All lambdas can have empty lists. Indeed each body has assignment e, including u h under u:A and h:e. So f i ↝ T(i) ↝ N. The first step changes the head of a receiver under a surviving lambda. Both steps are now permitted. In p:K, v:p i, k:Πz:p i.e the normal sorted subject k v can use the supply f,v,k with local declarations v:N, k:Πz:N.e. The specialized comparisons, also inside the product, are permitted. This time the result follows by the theorem, since Dₖ substitutions only require typing, with conversions at the sorted requested declarations. The [C089 argument](2026-12-15-lambdas-in-assignment-comparisons.md#eighth-test-where-the-restriction-enters-the-fixed-tests) applies for any number of local variables with a common decorated reading of the inputs. This example establishes the gain on this comparison, without asserting a strict inclusion of judgment classes.

There is a more general test, suggested in independent review. Require that for **every** raw simultaneous substitution σ and componentwise reduct Kσ ↝* K′, some Bσ ↝* B′ has fv(B′) ⊆ fv(K′). This includes representation, by confluence after the substitution and the reductions of the list. It is preserved by substitution, by stepping the list and by stepping B. In the last case join the two reductions, using nonincrease of fv on the witness side. It supplies exactly the B₀ used in test four, by the identity substitution and zero steps. This variant also covers a projection, for example taking B = T and K = [Π_:T.e], by projecting the reductions of the product. No extraction function on products is needed.

But in ★ consider instead

    f₁ = λu:e.Πy:u.Πk:((e → u) → e).k (λh:e.y) .

The only redex of f₁ e is the root. In the surviving lambda the body has assignment comparing with u by variable generation. Any possible list must mention u by the preceding test and confluence at a variable. Hence the root is forbidden. The original application and its normal form both have R sort e directly. Restricting which variables the assignment can use misses even this simple change.

## Sixth test. Charge the supplying application instead

The preceding obstruction suggests allowing a substitution **inside** an assignment if the actual term is available also at the smaller induction index needed there. There is a formulation with no lists and no stored assignments in the term. It can use the same lambda at different body assignments. This test is independent of the preceding extensions.

Put a natural number k on each lambda and a natural number i on each application. Write λᵏx:A.b and f @ᵢ a. Keep ordinary syntax elsewhere including the product. Permit the root beta step

    (λᵏx:A.b) @ᵢ a ↝ b[a/x]       if i ≥ k .

No side condition on the terms. Use compatible closure and write ≈ for conversion. The two closure conditions are immediate since both numbers persist until the root is consumed. We have confluence and product injectivity, and ordinary reduction and conversion on erasure.

Use raw telescopes with these decorations, giving each variable a further natural number ℓ in its declaration x:A[ℓ]. The judgment Jₙ has a natural number n. Every judgment and assignment must be scoped. The rules are as follows.

* Lookup x:A requires ℓ ≤ n. Axiom at any n, in any telescope.
* Change an assignment by ≈ at the same n without a sorting premise.
* Form a product at n with both premises at n, the codomain under x:A[0]. Use the original production rule of the table.
* At an application f @ᵢ a use the usual product assignment for f and an argument at its exact domain. The function proof is at n, the argument proof at n − i, requiring i ≤ n. Use the actual decorated argument in the return.
* At λᵏx:A.b require k ≤ n and n ≥ 1. Use the following rule.

      Γ ⊢Jₙ A:p        Γ,x:A[n−k] ⊢Jₙ b:B
      Γ,x:A[n−k] ⊢Jₙ₋₁ B:q        Ru(p,q,s)
      ----------------------------------------
             Γ ⊢Jₙ λᵏx:A.b : Πx:A.B

The rule is meaningful also for k = 0. In this case x need not be available at n−1, even though its name is in scope there. No rule tests the levels of free names in the assignment of a judgment separately. Below we give a direct inference theorem for J, without presupposing ordinary typing.

### Level changes

Admissible renamings into telescopes with convertible declarations may **lower** the levels of the images. Use induction on the proof. At lookup change back by ≈. Lift at the stated level in every binder premise. In addition one can increase n and all old levels by the same c ≥ 0. At a lambda both instances of n−k increase by c. At a product the induction gives the codomain under the new binder at c. Lower that binder's level back to zero. The application difference increases by c, and all inequalities still hold. In particular n can be increased leaving the context fixed by lowering every external level afterwards.

### Substitution and reduction

Suppose Γ = Γ₀,z:D[ℓ],Γ₁ and Γ₀ ⊢Jₗ a:D. Substitute a for z in the whole suffix, subject and assignment, retaining ranks and levels. This preserves every Jₙ derivation. Induct on it. At z the lookup test gives ℓ ≤ n, so use the preceding level change and weakening of the argument. Every other lookup uses its substituted declaration. Conversion commutes with substitution. The binder levels and all differences in the premises are unchanged, including in the proof of the actual assignment B under a lambda. The application uses the usual substitution identity.

Every compatible permitted reduction preserves Jₙ at the original assignment. At a root strip assignment changes on the function. The exposed rule for λᵏ gives the body proof under x:A[n−k]. Project the product comparison and change the argument's assignment to A. The actual argument is available at n−i, which is **at most n−k**. Increase to n−k, substitute and convert back using the instantiated codomain comparison. At a step on the argument, keep its proof at n−i by induction and change the return by conversion. At a binder domain change transport all proofs in the extension along the declaration comparison, leaving levels fixed, introducing and converting back if necessary. At a body step keep the assignment and its sorting. The other cases use induction and replay. This establishes the result before any R inference.

### Historical inference

Given Γ ⊢Jₙ m:T with |Γ| R-valid, some T ↝* V satisfies

    |Γ| ⊢R |m| : |V| .

Induct lexicographically on n and the derivation height. Lookup and axioms use validity. Product formation obtains exact sorts and the first gives the extended validity. Application and conversion use the decorated joins from test four, erasing the indicated reductions before using R. The argument induction is still smaller when i = 0, by proof height.

At a lambda obtain |A|:p by induction and extend. The body proof gives |b|:|V| for B ↝* V. Now reduce the **subject of the proof at n−1** along exactly this path. It gives V:q at n−1, possibly with greater proof height. The first induction index has decreased, hence |V|:q by induction. Form the product with the given rule and introduce. This proves the assertion even at zero where the lambda case cannot arise.

Thus a finite proof in these rules for a sorting gives that exact R sorting. For an ordinary judgment it suffices to have such a proof at a decoration of the given assignment, and, if it is not a literal sort, another for its sorting. Similarly recover context validity in order from proofs of the declaration sortings. The separate proofs can have different numbers, even in the common context, since they interact only through erasure. The conclusion is precisely historical postponement. One may also take independent permitted reductions of the declarations, subject and request when using consistent decorations, by the same transport and reduction argument as before.

The numbers are unrelated to the delay of complete developments in [C008](../research/claims/C008.md). A marked application can be contracted any number of times in surviving copies when the inequality holds. The decrease is charged only for entering the assignment sorting at an introduction. Thus this argument imposes no normalization requirement even for the permitted reductions.

### Finite tests on a given proof

For the example f₁ e of test five, mark the binder u and this supplying application with 1, using 0 elsewhere. The hidden sorting u:e at λh:e.y now has u available at n−1. Take n large enough for all introductions, say 4. The comparison to the normal form is permitted, keeping the residual numbers there. Thus even a parameter affecting an indispensable assignment can sometimes be supplied.

For a fixed finite proof with chosen comparison paths one can test existence of the numbers exactly. Use one unknown per application and lambda occurrence and propagate through all copying, final comparisons and rule equalities. Identify unknowns at matched occurrences in the proposed common reducts, and require i ≥ k at every proposed contraction. Along a proof branch the available level decreases by i upon entering an argument and by 1 upon entering the body assignment sorting. Thus a lookup bound for a variable introduced by a lambda is exactly

    k ≥ number of such sorting edges + sum of such argument costs

on the segment since leaving the lambda, including the first edge. Take all external levels zero. Product-bound variables also have level zero. For a solution to the displayed inequalities and contraction inequalities choose n large enough to make every required subtraction possible. Conversely every numbering of the given proof satisfies these constraints.

They are inequalities v ≥ c + ∑ w with nonnegative integer constants and repetitions allowed. In the directed graph from left-hand side to each summand, all members of a strongly connected component have to be equal. Process dependencies before users. Inside one component let a be the maximum of zero and the known right-hand sides without any internal summand. A constraint with a single internal summand requires its outside contribution to be zero. With two or more it also forces the component value to be zero. Reject exactly when these conditions fail at a, otherwise assign a. This produces the least solution if there is one, since increasing a value can never help any of its users. This test is finite for the **fixed** choices. It does not decide existence of different comparison paths or a different derivation.

## Seventh test. A conflict forced by one supplied expression

Use ★ with sort e, or use the same fragment of Ω⁺. Define

    M = e → e                          G = ΠU:e.U → e
    D(X) = Πu:(e → X).Πk:((e → X) → e).k (λh:e.u e)
    C = λH:M.λx:e.D(H x)              j = λz:e.z
    p = λc:(M → M).c (c j) e          S = p C
    N = D(D(e)) .

The denotation D(X) here is just the displayed expression. All names are fresh at each expansion. In particular D(X) has no free variables other than those of X. Both p and C are closed normal, of types (M → M) → e and M → M by R. In D(X) the assignment of u e is X. When X has R sort e this gives the displayed inner lambda assignment e → X by R. The enclosing application and formations then give sort e. The ordinary reduction

    p C ↠ C (C j) e ↠ D((C j) e) ↠ D(D(e))

has a normal endpoint. It uses the argument C twice.

### No numbering of the comparison

There is **no** decorated S which both has a J typing at any level and compares by ≈ with a decoration of N. This assertion allows arbitrary proofs in the displayed system and arbitrary extra external declarations.

Take kₓ on the binder x of C. Use i for the application H @ᵢ x in the **declaration of u**, ignoring its other occurrence. Inversion of the J typing of S gives the J proof of C in this very syntax. Let r be the level of introduction at x. The binder x is given level r−kₓ. Let d be the cost of applying the bound k in D(H x). The proof of the lambda on h is at r−d. The assignment of its body u e compares with the weakened H @ᵢ x by generation at u, product injectivity and substitution. The latter term is already normal. Consequently the proof sorting this assignment at r−d−1 gives, by confluence and subject reduction, a proof at that level of H @ᵢ x itself. At the lookup x this requires

    r−kₓ ≤ r−d−1−i ,       so       kₓ ≥ d+1+i .

Now comparison with any decoration of N requires actual permitted reduction to it, since it is normal. The only initial redex is p C. Its contraction supplies two copies of precisely the same marked C. To obtain the outer product the first copy must receive the second copy applied to j, then e. In the domain of the resulting first binder u the codomain of the arrow must become D(e). This requires applying the second copy's lambda on x at the application inherited from H @ᵢ x. Even if C j is evaluated before it is passed, the surviving lambda on x still has number kₓ. More explicitly the head of H @ᵢ x can only change by substituting for H. After that substitution the applied operator is C j or its reduct and must become λᵏˣx:e.D(j x), possibly with internal reductions. To reach a product the application itself must contract. This forces i ≥ kₓ, a contradiction. All comparisons inside its annotation are irrelevant to this inequality.

### Exact normal telescope

Take [C089](../research/claims/C089.md) with normal source

    a:(M → M) → e,    b:M → M,    g:G,    y:a b
    E = g (a b) y .

The source typing E:e is direct by R. Supply the two closed normals p,C and retain g:G, y:N. This meets all supply conditions by the displayed reduction. The raw instance g S y has R sort e. Reduce the domain in the assignment S → e of g S to N and apply. Yet there is **no** J typing of the raw instance in any decoration of this target. Indeed generation at g, whose declaration has no labels at all, gives g S an assignment comparing with S → e. Generation at y requires that the decorated S compare with the decorated N. And J has to type the same S as an argument. This is the contradiction just proved.

Unused declarations with type e can precede g in the local suffix in any number. The comparison really occurs in a normal supply. The negative statement is about a proposed derivation method at the **literal instance**. Both R and the weaker sorted-reduct conclusion of C089 succeed. In particular one could always use the normal instance with S already replaced by N in this example.

## Eighth test. Allow arbitrary comparison at an application that need not compute

Adapt the [two strengths of inference](2026-12-15-independent-copies-of-a-declaration.md#seventh-test-recover-every-r-proof-without-activating-the-subject) to the numbered system. Keep a single copy at an argument for now. Allow either constructor to be marked frozen instead of numbered. A frozen application or a frozen lambda never participates in a **root** contraction. All inner positions remain available. On terms write T ≼ V if for every raw simultaneous substitution ρ and every Tρ ↝* L some Vρ ↝* K satisfies |L| ↠ |K| in plain syntax. This is transitive by composition of the two replies and stable by substitution. It includes ≈ by confluence.

Use strong and weak judgments at n. In the strong rules of test six use the following premises.

* Keep strong lookup and axioms. At product formation use weak sortings. At an introduction use weak domain and assignment sortings and keep the decrease to n−1. A numbered lambda uses a strong body and x at n−k as before. A frozen lambda uses a weak body and x at zero.
* At a numbered application keep both premises strong. At a frozen application use both weak at n. Require a product assignment for the function but compare its domain to the argument assignment by **ordinary conversion of erasures**. Use the actual decorated argument in the codomain in either rule.
* Keep ≈ conversion. Allow any strong conclusion weakly too. A weak conclusion at T may change to V for T ≼ V.

These still give the inference theorem. Use both judgments throughout the proof with a strong actual for substitution. At a root, both constructors have numbers so the two needed premises are strong and the former inversion works. In a frozen application the erased comparison survives substitution, and a reduction of the actual changes the return by ≈. Levels for frozen binders lift as in the product case. The new comparison uses the identity substitution on the inference reply and then plain R assignment reduction. These facts give both inductions exactly as before. With all applications and lambdas frozen, one recovers every R proof weakly. In detail a fully frozen T precedes a fully frozen V if |T| ↠ |V|. Reductions of Tρ occur only within inserted images. Join the results for all uses of the same variable by confluence there, reduce each image in Vρ accordingly, and use the original erased path at the joined images. Thus the reduction rule lifts. All binder levels are zero, and the initial n can cover the maximum nesting of assignment premises in the given finite R tree.

This resolves the literal instance of test seven with every application frozen. In particular even just the final frozen application permits the comparison S ≡ N without any need to decorate its path.

### A single requested contraction still fails

In y:N consider

    (λz:S.e) y .

It has R sort e by reducing the assigned domain S to N. Its immediate contractum e likewise has R sort e. Nevertheless **no weak proof at any assignment** permits that root contraction.

Indeed the root and its lambda have to be numbered. Their strong premises, after stripping final changes, require S ≈ N by generation at y and projection at the lambda. They also provide a weak proof of the displayed S as a subject. Thus both copies of C again have exactly the same numbers. Even if internal applications may be frozen, reaching N still forces the λ on x and the indicated application H x to be numbered and i ≥ kₓ. We check carefully the other inequality, since a weak assignment change can alter numbers.

Write X = H @ᵢ x. Under u:e → X every weak assignment B of u e satisfies X ≼ B. Indeed the assignment of u in that application, say Πt:A.Y, must satisfy

    (e → X) ≼ Πt:A.Y .

This follows from lookup, conversion and transitivity. Given a request on Xρ, make the same request in the codomain of the arrow. The answering product has a reduct of Yρ as codomain. Project the erased comparison to that codomain and instantiate t by e. The left side ignores t, which gives the required comparison with Y[e/t]. Further assignment changes preserve it. This calculation uses only the weaker premises, so it covers a numbered application too.

At the identity substitution, X ≼ B gives a permitted path from B to H @ⱼ x, with j possibly frozen, since the erasure of X is normal. Now substitute λⁱw:e.e for H and ask for e from X, leaving x free. This is a test with a raw substitution. The chosen image even has ordinary type M, with later declarations specialized accordingly. An answer from B must erase to e itself. By confluence the instance (λⁱw:e.e) @ⱼ x also reaches e. Hence j is numbered and j ≥ i. The weak sorting of B therefore yields, by reduction to H @ⱼ x **before** substitution, the same lookup inequality as in test seven, with j in place of i and d taken as zero for a frozen application of k. This gives kₓ ≥ 1+j > i, the contradiction.

This is a failure to decorate a single needed redex even when there is an R answer after the step and the body ignores z. In particular a proof strategy that asks for the active redex before it notices that the argument will be discarded can fail. No counterexample to [C068](../research/claims/C068.md) or [C106](../research/claims/C106.md) follows.

### The actual supplied function and a dependent result

It is possible to require the use of the argument, also as a function with a dependent codomain. Write Y(X) = Πt:X.P t in the following context.

    P:N → e,   v:N,   k:P v → e,   y:Y(N)
    (λz:Y(S).k (z v)) y .

Here Y(S) sorts in R. Under t:S reduce its assignment to N to form P t. In the body, reducing the domain of the assignment of z to N gives z v the exact assignment P v. This gives the abstraction type Y(S) → e. Reduce its domain to Y(N) and apply. The contractum k (y v) has R sort e by lookup and application alone.

To permit the displayed contraction, strong generation at y and the lambda again forces Y(S) ≈ Y(N), with any chosen labels on all applications. Project the domains to obtain S ≈ N. The weak sorting of the literal domain Y(S) has a weak sorting of S as its first formation premise. This is the very conflict just proved. Thus the obstruction is present with a dependent codomain even though the assigned result of the call is shared exactly.

### Focused kernel check

Here is the complete Lean input for the R side of the last two tests. It checks both telescopes closed by products and the two further products with a requested contraction. It uses [Certify.certificate](../formal/FrontierResearch/Certify.lean) on ordinary terms in ★, without the numbers.

```lean
import FrontierResearch.Certify
namespace FrontierResearch.LevelControl
open Tm Loop
open Delay (P)
def M := arr s s
def G := pi s (arr (var 0) s)
def frame (X : Term) : Term :=
  pi (arr s X) (pi ((arr (arr s X) s).ren Nat.succ)
    (app (var 0) (lam s (app (var 2) s))))
def C := lam M (lam s (frame (app (var 1) (var 0))))
def p := lam (arr M M) (app (app (var 0) (app (var 0) (lam s (var 0)))) s)
def S := app p C
def N := frame (frame s)
def target := pi G (pi N (app (app (var 1) S) (var 0)))
def source := pi (arr (arr M M) s) (pi (arr M M) (pi G
  (pi (app (var 2) (var 1))
    (app (app (var 1) (app (var 3) (var 2))) (var 0)))))
def active := pi N (app (lam S s) (var 0))
def dep (X : Term) : Term := pi X (app (var 3) (var 0))
def dependent : Term :=
  pi (arr N s) (pi N (pi (arr (app (var 1) (var 0)) s)
    (pi (dep N)
      (app (lam ((dep S).ren Nat.succ)
        (app (var 2) (app (var 0) (var 3)))) (var 0)))))
theorem used : R P [] dependent s := Certify.certificate (k := 24) (by rfl)
#print axioms used
theorem root : R P [] active s := Certify.certificate (k := 24) (by rfl)
#print axioms root
theorem both : R P [] source s ∧ R P [] target s :=
  ⟨Certify.certificate (k := 24) (by rfl), Certify.certificate (k := 24) (by rfl)⟩
#print axioms both
end FrontierResearch.LevelControl
```

All three declarations reported only propext and Quot.sound. The impossibility statements concern the new auxiliary systems and are ordinary proofs.

## Relation to the open problem

These are ordinary proofs, with the specified kernel checks of the controls. Independent readings covered the stored-field proof, the representation and dropping argument, the indexed inductions, and the strong and weak contradictions. The general representation, second check on a weakened assignment and proof-height clarification incorporate those reviews.

For an ordinarily sorted ready term in an R-valid context, a numbered proof at the given sort excludes an infinite tree passing the [two-branch test](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation), since such a tree precludes even the starting R sorting. This applies also to the version with frozen applications. The conflict above shows why inability to find such a proof, even on a single specified comparison, does not produce a negative example. Nor can a loss be required to exhibit the head pattern inside the same term, by the [paired binders](2026-12-14-head-test-limit.md). The [printed rule](../research/claims/C001.md) remains separate.

**Next question.** Can we allow different costs for the two copies of C in the instantiated expression while preserving their dependent typings? In the example only one copy needs a large budget. In the general comparison these same copies can also occur as indices in a later assignment. They must then serve the typed comparison as well as the substitution that exposes the function.
