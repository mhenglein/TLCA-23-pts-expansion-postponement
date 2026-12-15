# Omitting variables in a finite reduction graph

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7729098210) · [Problem](../research/problem.md)

**Result.** For two independently omissible variables, [three remaining contractions](#fifth-test-three-contractions-always-suffice-for-a-positive-result) suffice for a positive answer. If the two omissions are single steps, [five suffice](#sixth-test-if-each-variable-can-be-removed-in-one-step). Raising either bound by one is equivalent to historical EP. The second threshold applies already to [two disjoint calls](#seventh-test-the-six-steps-can-be-in-independent-arguments) with sorted domains throughout. A [projection argument](#eighth-test-a-positive-result-with-arbitrarily-many-steps) also gives an unbounded sufficient condition. Historical EP is open.

## Plan before investigation

Try to prove [joint omission](2026-12-15-recognizing-a-demand-for-a-sorted-assignment.md#seventh-test-two-ways-to-eliminate-a-variable) by descent on the remaining reductions of the subject. Determine first whether every visible path can be made finite. If so, test whether two steps which do not copy or overlap can still depend on each other. Inspect the **actual returned assignments**, including the arbitrary local telescope from [C089](../research/claims/C089.md). Compare [C066](../research/claims/C066.md), [C067](../research/claims/C067.md), [C096](../research/claims/C096.md) and [C116](../research/claims/C116.md) before drawing any conclusion from the graph. Pivot within eight unsuccessful tests.

## First test. Keep the telescope in an assignment

Use the mixed table Ω⁺ for the question of historical expansion postponement (EP) in arbitrary PTSs, and separately ★ for EP in ★. The distinguished isolated sort is e, as in [C099](../research/claims/C099.md). By isolation a term of ordinary sort e has literal R sort e as soon as it has any R type. Use ↠ for raw compatible β reduction, including zero steps.

We use the following consequence of a negative answer to EP. The proof is included to specify the assignment that must be read after reduction. Take [C089 Seven](../research/claims/C089.md#tests) with a source telescope Z, target Γ of arbitrary required minimum length and actuals σ. With E = k (λd:e.g e) the normal seven-node term, use

    Z ⊢R E:e       Eσ = E       no R typing of E in Γ
    Y = ΠZ.E       I = (λZ.E) σ
    U = Y → ΠZ.(λZ.E) Z
    q = λz:Y.z        V = Y → Y .

Use fresh copies of Z in the nested bindings. The two terms Y and q are closed normal, V is closed normal, and U is closed and reaches V by copying all the telescope variables. Each of U,V,Y has R sort e in the empty context, q has R type V, and I has R sort e in Γ. These are the [start of the C096 route](../research/claims/C096.md#proof) and its endpoint. In particular no location of the first failed step on that route is assumed. Partial applications at σ use domain joins, both here and below.

Under a list of variables bⱼ:U, let J be any nonempty list of their indices. Write b[J] y for their composition applied to y:Y, with the first index outermost. Define

    C_J(b) = Πy:Y.ΠΓ.Πl:((e → I) → e). l (λd:e.(b[J] y) σ) .

Here Γ has been weakened past b and y and is bound completely. The leaves σ include the original target locals. They can be arbitrarily numerous. The following two facts will also apply to any fixed order of the list.

1. With the indicated variable declarations, C_J(b) has R sort e. Give each inner b the reduced assignment V to obtain the inner chain at Y. Use U for the first b. Its application returns ΠZ.(λZ.E) Z regardless of its operand, so after σ the assignment is I itself. This justifies the lambda, the argument of l and then all the products. More generally one can use any closed R terms in place of the b's if the first in J has type U and the remaining ones in J have type V. Alternatively use exact substitution when they all have type U.
2. With all the b's in J replaced by q, **no reduct** has any R sort. The only reductions in q applied repeatedly to y delete identity calls. The result remains headed by y or an identity applied to a shorter chain, and neither exposes a lambda. Thus under σ every reduct is still a chain on y followed by the very same normal actuals. Each such chain has only assignment Y when typable, by normality of Y and V and inversion at the written identities or y. Hence every assignment of the spine is below Eσ. Any sorting of any reduct of the surrounding products reopens under the original y:Y and Γ by assigning the variables at their reduced declarations. Invert the application of l and the lambda at d. This gives a sorted assignment below Eσ. Remove d and l by strengthening, and y by strengthening since Γ and Eσ are independent of y. This contradicts the original absence in Γ. This is the open-side inversion of [C096](../research/claims/C096.md#where-the-bad-step-would-be), allowing a finite chain in place of its one identity.

The extension of fact 2 to the following wrapped copies will be useful. Allow any new independent variables and replace each copy of q by any finite nesting

    m ::= q  |  (λs:P.m) p

with P a new type variable of sort e, p a variable declared at P, and s unused. These can be weakened into the display. Each reduct of m is of the indicated form. Every R assignment of m is V by induction and inversion, including for reductions under further declarations. At a chain m w a contraction at that application can occur only with literal q, and gives w. All other steps are internal to m or w. Thus the preceding assignment bound and impossibility apply to every reduct, after removing the independent variables too. No R sorting of I after a prescribed reduction has been assumed.

## Second test. A fixed family of independent identity steps

For n ≥ 1 use the following closed normal types. Superscript n denotes n curried inputs, not a product of n copies.

    Bₙ = ΠX:e.(Xⁿ → e) → X → e
    r_S = λX:e.λF:(Xⁿ → e).λx:X.F d₁ … dₙ
    dᵢ = (λv:X.v) x    for i in S,      dᵢ = x otherwise .

Here S ranges over subsets of {1,…,n}. Every r_S has R type Bₙ by direct introduction and application. For a context containing h and k consider

    M_S = λd:e.h r_S e             T_S = k M_S .

The free variables h,k have fixed positions. There are exactly |S| redexes in T_S, one in each selected argument. Each reduction removes one selected index. No redex can be created by a step. Thus the full graph from T_all is the Boolean lattice on n coordinates with arrows deleting one index. Each path has length at most n, no step duplicates anything, and the two operands at every site are the identity at a variable and a variable at its **exact** R type. All assignments inside the displayed r's are available from the common rules.

### A necessary constraint in every context

For arbitrary R-valid declarations, if M_S has some R typing then M_D has an R typing at the very same assignment for every D containing S. Moreover, if T_S has a given R typing, T_D has it too. This includes the case of a prescribed R sort.

Invert at h r_S e. Apply h at the same input type to r_D. This is legitimate because every R assignment to r_S is Bₙ. To see this invert the three lambdas. The inner application of the variable F to the n arguments can only return e, and all the indicated products in the assignments are normal. The resulting assignment after applying h to r_D reduces to the old one by contracting just the additional identity calls in all copies in the return. Thus recreate the application to e with the old assignment. Rebuild the lambda with its original sorting and assignment reductions. The final application to k can use the same product and then reduce the assignment to the old one in exactly the same way.

In particular the indices S for which T_S has R sort e form an upward closed family. The same is true for mere R typability of M_S. If the top member succeeds, EP would make every member succeed by ordinary subject reduction.

## Third test. A complete classification of the possible outcomes

**If EP fails, every nonempty upward closed family occurs** in test two. For each family one can use just h and k with closed R-sorted declarations. The same family gives both success at M_S and success at T_S. For M_S only h is needed. All the information about the family and the unbounded C089 input is in the declarations. The syntax of the subjects depends only on n and S.

For the proof choose the nonempty complementary sets J of the maximal excluded subsets. List each in increasing order. Membership of S is precisely the condition of meeting every J. Use the nondependent arrows

    Φ(b) = C_J₁(b) → … → C_Jₘ(b) → e
    F₀ = λb₁:U.…λbₙ:U.e → Φ(b)
    a = (λv:U.v) q
    h : Πw:Bₙ.w U F₀ q
    k : (e → Φ(a,…,a)) → e .

Use Φ = e for an empty list. The first test gives the R sorting of Φ in the formal b's. Thus F₀ has R type Uⁿ → e and the assigned return of w U F₀ has domain U which reduces to V to accept q. Hence the declaration for h has R sort e. Likewise a has type U exactly, so exact substitution sorts Φ(a,…,a), justifying k.

The first product in the assignment of h r_S is obtained by head steps

    r_S U F₀ q   ⇝   e → Φ(b^S)
    bᵢ^S = a  for i in S,       bᵢ^S = q  otherwise .

Thus h r_S e has the exact assignment Φ(b^S) by R, without any sorting claim. Every other R assignment reduces from this one by inversion at h, reduction through the first application and [first-product factorization](../research/claims/C068.md#which-product-is-relevant) at the displayed path.

If S meets J, erase the initial q's in that chain, by contracting each q on the rest of the chain until the first retained a. The remaining occurrence there has R type U while every inner member has type V by assignment reduction if necessary. The first test now supplies an exact R sort e of the resulting reduct of C_J(b^S). The choices are independent in the several arrow domains. This gives a sorted reduct R₀ of Φ(b^S) for every allowed S. Hence M_S has R assignment e → R₀. To type T_S, join that assignment with the domain of k by reducing just that domain and the argument assignment. All bᵢ^S are convertible to a. This gives literal R sort e.

Conversely if S misses J then every reduct of Φ(b^S) retains a domain below the all-q instance of C_J. Even under earlier arrow binders its sorting would contradict the first test, by strengthening out those unused binders. Any typing of M_S gives a sorted assignment for h r_S e under d:e, hence a sorting of such a reduct, impossible also after dropping d,k,h. Any typing of T_S would include one of M_S. This proves the classification. All judgments used to build the contexts were R judgments, including the uses of the normal identity q at its reduced input type.

For example use n = 2 and just the set {1,2} for J. The top and the two single contractions give three terms of sort e. The only common reduct of the two successors is their normal form and it has **no R typing**. Thus it suffices for EP to prove the missing corner in this single fixed square with arbitrary valid h,k, under the assumption of the three sortings. In [C066](../research/claims/C066.md) and [C067](../research/claims/C067.md) the tests are closed and their terms vary. Here both steps are in disjoint arguments of one variable inside a closed operand. The exact same single-variable version works for mere typability of the three lambdas M_S, by retaining h alone. At n = 1 this is the earlier [one-declaration criterion](2026-12-15-testing-the-first-supply.md#a-second-fixed-test-using-only-one-declaration). The point of allowing arbitrary n is that no further restriction on the possible pattern of successes can be assumed in a proof by induction on independent steps without itself implying EP.

A subtlety about the assignment of M_S is worth recording. All successful M_S in the construction have a **common** R assignment. Take e → Φ(q,…,q) and in each chain contract all the q calls on y, keeping the contexts, I and σ untouched. All the chosen e → R₀ reduce to this assignment. One should not ask to restore any initial q calls already consumed when constructing R₀. If the family is proper, this common assignment has **no R-sorted reduct** by the all-q argument. Reducing to it before introducing the lambda would not supply the required formation premise.

## Fourth test. Exactly nine subjects for joint omission

The independent identity steps do not remove any free variables. Here is the variant needed for [the preceding question](2026-12-15-recognizing-a-demand-for-a-sorted-assignment.md#seventh-test-two-ways-to-eliminate-a-variable). Extend h,k by P:e,p₁:P,p₂:P. Use n = 1 in Bₙ, use a single b and J = (1), and take Φ = C_J itself. Keep the two declarations of test three with this Φ. In r replace the last argument supplied to F by the following expression in x. For a variable y and a body D in y, write

    Lᵢ⁰(y.D,z) = (λy:X.λs:P.D) z pᵢ
    Lᵢ¹(y.D,z) = (λs:P.D[z/y]) pᵢ
    Lᵢ²(y.D,z) = D[z/y] .

Use fresh unused s's. At (i,j) in {0,1,2}² use

    Dᵢⱼ(x) = L₁ⁱ(y.L₂ʲ(v.v,y),x)
    rᵢⱼ = λX:e.λF:X → e.λx:X.F Dᵢⱼ(x)
    Tᵢⱼ = k (λd:e.h rᵢⱼ e) .

Each rᵢⱼ has type B₁ by R. Here P and the p's remain free. The rᵢⱼ use a different indexing convention from test two. Starting at (0,0), these nine terms are the entire reduction graph. A step increases exactly one coordinate by one and every such move is available. Indeed z at each use of L is a variable and remains a variable through all the outer steps. The first step in L removes the y binder and the second discards the pᵢ. Steps inside its body commute with that substitution of a variable and with removal of the unused s. The rest of the term is normal with unchanged variable heads. The terms are distinct by their surviving binders and the presence and position of each pᵢ. Every path to normal form has length four. The only reduct missing both p's is T₂₂.

Under EP failure the R-sorted vertices of this graph are **exactly those with i = 0 or j = 0**. This includes a vertex omitting p₁ and a vertex omitting p₂. It excludes T₂₂. The result uses just the two closed declarations followed by the three displayed parameters.

To verify it, the first product in the assignment of h rᵢⱼ is e → C_J(b), with b given by Dᵢⱼ(q) at X = U. Use first-product factorization as before. If i = 0, the body of the outermost λy has type P → U under y:U. Indeed each of the three inner expressions there has type U by exact use of y and introduction at P. The assigned domain U of that outer operator reduces to V to accept q. This gives b:U after supplying p₁. If i > 0 and j = 0 apply the same argument to the inner operator with input q, and if necessary reintroduce and apply the remaining dummy lambda at P. Thus C_J(b):e by exact substitution. To type the enclosing Tᵢⱼ join the domains as in test three since b and a both reduce to q.

If i,j > 0 only dummy wrappers around q remain. The extended impossibility statement of test one applies. Thus even the lambda operand of k lacks every R typing. An erased input pᵢ can be removed by the second local step, but by then the decisive first step has already been taken. In this example the first loss is at either of the two non-erasing calls on a variable, after the other one has been consumed.

Consequently joint omission on just this **fixed finite graph** is equivalent to EP for the two indicated questions. In the positive direction use confluence and EP. The implication to EP tests arbitrary R-valid closed declarations of h,k followed by the three parameters, conditional on the three R sortings at (0,0),(0,2),(2,0). In particular induction on lengths of visible reductions would already have to settle the loss at the interior of this graph. The unbounded part is inside the declarations.

## Fifth test. Three contractions always suffice for a positive result

There is a sharp lower bound for the simultaneous omission problem. In **any** PTS take an R-valid context ending in two variables p₁,p₂, neither used in the other's declaration. Suppose T has R sort s. Suppose T has two reducts with R sort s, each missing one of these variables. The variables to omit are free variables of the **subject**. If every reduction path from T has length at most three, some reduct with R sort s omits both. The assertion remains true if the sorts of the three given judgments may differ and only some sort is requested.

Here length counts all individual compatible β contractions, including in annotations. It bounds every reduction path, not just a shortest path to a normal form. We need three observations.

### Deleting an unused operand is safe

A step contracting (λv:A.b) a with v absent from b preserves any R sorting of the surrounding term, exactly. One proof is to use [C112's marked step](../research/claims/C112.md#why-the-offending-instance-comes-from-the-subject). Every instance of this origin still has the binder absent from the body, by capture avoidance and reduction. In any R typing of the redex, the body's assignment is independent of that binder by [agreement](../formal/FrontierResearch/Thin.lean). Strengthening types the contractum at that same assignment with the binder removed, and hence at the actual application assignment by reduction. This suffices for Returns by reflexivity of the comparison. A marked step at this origin thus preserves the literal sort. This covers steps within annotations or inside operands whose own typings are used to determine hidden assignments.

If one of two one-step reducts of T was made by such a deletion, and the **other** reduct is R-sorted, some R-sorted common reduct exists at the other's sort. Commute the first deletion across the second step. At disjoint positions repeat the deletion. If the second step is inside it, the deletion is still possible and the result is unchanged or has the second step performed in the surviving body. If the second is outside, substitution either erases the deletion, keeps it or makes one copy for each surviving occurrence. Each copy is still a deletion after capture-free substitution. Contract all copies. This yields the corresponding reduct of the first branch by the substitution equation, and preserves the sort at each deletion. A coincident step requires no commutation. Consequently any two variables separately omitted by such a peak are jointly omitted by a sorted reduct.

### When a used binder removes a free variable

Suppose R-sorted M contains p which is one of the two variables, and one step removes **every** occurrence of p. Let the redex be (λv:A.b) a with v occurring in b. Then the only occurrences of p in M are in A. All others would survive the substitution, since a is used. In particular every enclosing local binder whose **scope contains the redex** has a declaration free of p. By inversion at the redex, a has an R assignment W with A ↠ W. This assignment does not use p. Indeed all variables in the local context except p have declarations independent of p, and a does not use p. Apply agreement, or permute p past the independent declarations and use strengthening with agreement. Thus A contains p and has a reduct without p. There is at least one redex **strictly inside the displayed call**, in its annotation A.

For counting, any term with m distinct redex positions admits a path of at least m steps. Contract the chosen positions from the inside out. An enclosing application of a lambda remains such an application when an internal position changes, and disjoint positions survive. Additional created redexes need not be contracted.

### Proof of the bound

Assume no R-sorted reduct omits both, with the sorts interpreted as in the assertion. A normal form of T omits both, by confluence and absence of new free variables under reduction. Every reduct has such a normal form by the path bound.

Take a successful branch M omitting one variable. It still contains the other. Its remaining maximum path length is at least two. Otherwise its path to normal form consists of a single step removing that other variable. A deletion gives a sorting at the normal form. A non-deletion requires two available redexes by the preceding observation. Both are impossible.

Neither branch can already be T, since then the other would omit both. As every path has length at most three, the two successful branches must therefore be one step each. Neither step can delete an unused operand, by commutation. So the two redexes have annotations A₁,A₂ containing respectively all occurrences of p₁,p₂, each with an internal redex. Neither annotation can contain the other. Otherwise the step discarding the outer annotation would already remove both variables. They are therefore disjoint. Moreover neither of the two selected calls is inside the other's annotation, for the same reason. Counting the two selected redexes and one internal redex in each annotation gives four distinct positions in T, a contradiction.

Combining with test four, for the isolated mixed systems the length-three bound can be increased to four **iff EP holds**. In this statement use the original sort e and the two independent parameters of test four. With EP true there is no need for any length bound. This result concerns removing variables. The disjoint square in test three shows why the length-three argument cannot be used to claim sorted common reducts for general peaks.

## Sixth test. If each variable can be removed in one step

Under the hypotheses of test five, require the two successful branches to consist of **one contraction each**. Then every instance whose paths have length at most **five** has a positive answer. A uniform increase to six would imply EP. We give both proofs.

### The longer bound

Assume failure of joint omission. As in test five, each of the two distinct one-step omissions must discard an annotation Aᵢ containing all occurrences of pᵢ. Neither annotation contains the other or either selected redex. In the R typing of the selected redex, its operand has an assignment Wᵢ below Aᵢ omitting pᵢ.

Each Aᵢ must admit a path of length at least two. Indeed Aᵢ is R-sorted by inversion. If no path has length two, its reduction to Wᵢ is a single step and, by the used-binder observation in test five applied **inside the annotation**, must be a deletion. The variable pᵢ can be permuted past the other independent declarations into last position. Such a deletion would give a one-step pᵢ omission from T, which by commutation with the other given omission suffices. This is a contradiction. Perform two steps in each of the disjoint annotations, then both selected steps from the inside out. Their root redexes remain present. This gives a path of length six.

### Obtaining a normal assignment without a sorting

We first need two different ways of forming an assignment. Use the single-index notation of test four. In particular, C(b) means the one-index C_J and F₀ = λb:U.e → C(b). Write r = λX:e.λF:X → e.λx:X.F x and let

    H(b) = Πw:B₁.w U F₀ b
    h : H(q)         k : (e → C(a)) → e
    N(j) = k (λd:e.j r e)       N = N(h) .

By test four, N = T₂₂ is normal and has no R typing. This holds before adding the three unused parameters too, by weakening. But under j:H(a) the term N(j) has R sort e. Indeed j r e has the assignment C(a) which has that sort. Both H(a) and H(q) have R sort e, and H(a) ↠ H(q) by a ↠ q. Therefore we can declare

    g : (λj:H(a).e → N(j)) h
    m = g e .

This declaration has R sort e by domain reduction at the application. Its first product is exactly e → N, so m has assignment N and every R assignment of m is **literally N**. This holds under additional declarations by variable inversion and first-product factorization. In particular m cannot have a sorted assignment there. Just declaring g:e → A for an R-sorted A above N would not give the required conclusion.

### Two annotations that separately work

Take an older R-sorted A₀ reducing to N by using the unguarded identity, replacing x in the last argument of r by (λv:X.v) x in N(h). This is the successful case of test three with Φ = C. Extend by

    l : (e → A₀) → e        P:e       p₁:P       p₂:P .

For Aᵢ use the same expression as A₀ but replace that identity call by

    (λv:X.λs:P.v) x pᵢ .

Then Aᵢ:e by exactly the one-layer calculation of test four. To spell it out, the first product in the call of h at the altered r has return C((λv:U.λs:P.v) q pᵢ). The supplied term has R type U by joining at V and then applying to pᵢ. This return is therefore R-sorted, and the outer k accepts the lambda by joining the arrow domains. Each Aᵢ has a forced route of length two to N. Only N omits pᵢ along that route.

Now in the extended context use

    Qᵢ(z) = (λv:Aᵢ.v) z
    T = l (λd:e.Q₂(Q₁(m))) .

These are expressions, so Q introduces just the one displayed call. The term T and its reducts from contracting either Qᵢ at once have R sort e. The innermost call on m uses domain reduction to N and keeps its own assignment Aᵢ. For both together join A₁ with A₂ at N, retaining return A₂. The retained assignment is sorted so the enclosing lambda can be introduced. Then l accepts its argument by joining with e → A₀. The two one-step reducts each omit one of the variables.

All reductions change the two annotations on their forced routes, or contract one of the two identities, possibly erasing the unused remainder of its route. The argument m is normal neutral. Thus the maximum length is six and is attained by reducing both annotations first. In any reduct lacking both variables a surviving Q must have annotation N, which has no R sorting even in the extension. If neither survives the body of the lambda is m, which has no sorted assignment. Thus **no reduct omitting both variables** can be R-typed. This establishes sharpness conditionally, retaining only a finite visible graph and the original unbounded local length inside H and its data.

## Seventh test. The six steps can be in independent arguments

The example in test six has two nested calls with annotations which themselves lose their sorts. Neither complication is required. The bound of five is sharp conditionally even with two **disjoint** calls, the same closed normal lambda as operand and the following additional properties.

* The written annotation of each selected call has a unique route of two steps to the normal introduction type of that operand. Every term of the route sorts by R at e in the same context.
* Each selected call is an identity, applied using only reduction on its assigned domain. Every reduct of each individual call has the same normal R assignment.
* The subject has exactly sixteen reducts including itself. Omitting the two designated variables is possible by the two one-step contractions separately. No joint omission with an R sort is possible.

We prove this under failure of EP. Keep the one-index C, F₀, a and r of test six. Use r⁺ for the version with last argument (λv:X.v) x and rᵢ for the version with last argument (λv:X.λs:P.v) x pᵢ. Put

    B = B₁           L = B → e           f = λw:B.w U F₀ q
    K(b) = Πp:L.p b              K = K(r)
    D(b) = K → K(b)              D = K → K
    j = λu:K.u                   z(b) = (λv:D(b).v) j .

Use b of type B here. All these declarations and terms have the indicated R typings, in particular f:L. Every rᵢ and both its further reducts have type B by direct verification. Consequently D(rᵢ) has the route asserted, D is closed normal and j has introduction type D. For b any of the r variants, z(b) has R type D(b) by reducing the input to D to accept j. Every reduct of the call still has type D, including the root result j. The term z(r⁺) is closed.

Now for two inputs b₁,b₂ of type D(r⁺), use the following expression. Here b₁ and b₂ stand for functions on K, distinct from the arguments of K(–) above.

    Ψ(b₁,b₂) = Πy:K.Πt:((e → C(a)) → e).
                      t (λd:e.(b₁ (b₂ y)) f e) .

This has R sort e in the displayed generic context. Give b₂ type D and use b₁ at D(r⁺). Applying its result to f yields assignment f r⁺, reducing by head steps to e → C(a). Thus the body below d has assignment C(a), which has R sort e. The other declarations are R-sorted as well.

Take the following two closed declarations in order, then add P:e,p₁:P,p₂:P.

    g : Πb₁:D(r⁺).Πb₂:D(r⁺).e → Ψ(b₁,b₂)
    l : (e → Ψ(z(r⁺),z(r⁺))) → e .

These are valid by the preceding calculation and exact R substitution. Use the **fixed subject**

    T = l (λd:e.g z(r₁) z(r₂) e) .

Reducing independently inside the two arguments gives the whole graph. For each coordinate there are exactly four possibilities, namely z(rᵢ), z(rᵢ′), z(r) and j, where rᵢ′ is the intermediate reduct retaining only the dummy call. Indeed j is normal and the two annotations in the routes differ only inside the single occurrence of the corresponding r. From each remaining z there is also a root step directly to j. There is no redex elsewhere. The maximum path consists of three steps per argument, and the direct root steps are disjoint. To omit pᵢ one must reach z(r) or j in that position.

Write u₁,u₂ for the chosen arguments after any of these reductions. The inner g spine has exactly Ψ(u₁,u₂) as an available R assignment. Join each domain at D, without reducing the return. Every assignment is below this one by variable and application inversion.

**Positive vertices.** If either argument is still intact, Ψ(u₁,u₂) has an R-sorted reduct. Inside its chain reduce any preceding argument to j and apply the identity. At the first intact uᵢ use D(rᵢ). Use D at any following position. Thus the result of applying the chain to f has assignment f rᵢ. The first product there has return C((λv:U.λs:P.v) q pᵢ), sorted and convertible to C(a) by test six. Hence in the indicated reduct of Ψ the lambda can be introduced and t accepts it by joining the domains. Use this sorting at the surrounding lambda of T, and join with the assigned domain of l. The join exists since the arguments in that declaration and the given ones all reduce to j. This proves R sort e, in particular after either direct root step.

**Negative vertices.** If neither argument is intact, no reduct of Ψ(u₁,u₂) has an R sort. In any reduct, the chain b₁ (b₂ y) instantiated at these u's can lose a link when that link becomes j, but always ends at y. It cannot expose a lambda. For either remaining link every R assignment of the operator is below D(rᵢ′), by inspecting the identity with that annotation, subsequent domain reductions, and the possible application to j. The identity j itself has only assignment D. Thus any R assignment of the chain is below K(rᵢ′) for one of the remaining links or below K if there are none.

Now the operand f can have reduced under the binders of Ψ. Every assignment after applying to that reduct is still below f rᵢ′, or f r, respectively, by componentwise reduction in K and substitution. After the next application to e the assignment is below the corresponding first return by head factorization. That return is C((λs:P.q) pᵢ) or C(q). Neither has any R-sorted reduct by test one. Inverting the required introduction at d and strengthening out the extra binders excludes the sorting, and therefore any typing of the corresponding reduct of T.

This gives the complete pattern on the sixteen vertices. Nothing in the varying declarations has been required to normalize. Even though the two selected domains normalize with their R sort intact, the activation of the operator **at f** still passes the entire C089 demand to the hidden assignment. The individual argument proofs give no sorting of that assignment.

## Eighth test. A positive result with arbitrarily many steps

Use any PTS. Let M be D-typed. Select any finite sets A and B of redex positions of M. Write M[A] for their parallel development. This means develop recursively under the constructors, contracting a selected redex with its developed body and operand, otherwise retaining the node. If a selected outer redex discards an annotation, any selected positions in that annotation have no effect. Positions may nest. Only positions of the **original** M are selected.

Use [C112](../research/claims/C112.md#what-a-failed-call-must-supply) at each selected position in its own original scope. Returns means that in every ordinary instance with independent subsequent reductions of the three fields, any R typing of the call has an answer for its literal contractum at the actual assigned result. The comparison and the answer are those of C112.

**Claim.** Suppose M[A] and M[B] have R sorts. If all positions of B outside A satisfy Returns, then M[A ∪ B] retains the sort of M[A]. The symmetric condition suffices to retain the sort of M[B]. More generally the common reduct is obtainable from M[A] by a sequence of marked steps at just the positions of B outside A. Thus if these two branches omit different variables, the stated condition suffices for joint omission. There is no bound on the number of positions, copies of a residual, local declarations or subsequent unselected redexes.

For the proof add a single new position i to A. Use [Mark](../formal/FrontierResearch/ResidualCallMark.lean) at the source of i. We have the step

    M[A]  →  M[A ∪ {i}]       by Mark, possibly the identity.

Induct down the syntax from the root to i.

* At i itself the outer call is still present on the left, with fields individually reduced from the original ones. Use the identity ordinary map there and the root clause of Mark with identity steps on body and argument.
* At uncontracted nodes take the structural clauses and identity off the path. When moving under a binder whose declaration has developed, change the context of the induction result by [Mark.change](../formal/FrontierResearch/ResidualCallMark.lean). Ordinary generation and subject reduction sort both versions of the declaration. The variable at the new one takes the old declaration by ordinary conversion. If the changed position lies in the declaration itself, the body step is identity under the left declaration.
* At a selected redex above i the annotation is discarded. If i is in it, choose identity. Otherwise use [Mark.inst](../formal/FrontierResearch/ResidualCallSub.lean#L45) on the body and operand steps. For the required ordinary judgments use the developed body at the original binder, and the developed operand at its original domain. Both follow by ordinary generation, conversion at the original redex and subject reduction. This operation accounts for every copy of a selected position in the operand. No application of Returns at the common outer redex is required.

Iterate this statement in any order on B outside A. Each marked step is a raw reduction. Positions lying in annotations already discarded by a selected ancestor give identity steps and need no hypothesis. One may add the outermost positions first to take advantage of this. When the new position satisfies Returns, [C112's carrying result](../formal/FrontierResearch/ResidualCallCarry.lean) preserves the sort exactly. This proves the claim. In particular a peak without any sorted common reduct requires a position with a [failing instance](../formal/FrontierResearch/ResidualCallFailure.lean) in **each** difference of position sets. The two positions are distinct. The data witnessing failure of Returns need not be distinct, simultaneous, or the literal calls in M.

One can also continue beyond a development. For example suppose M[A] omits one variable and all positions in A satisfy Returns. If some arbitrary reduct N of M is sorted and omits the other variable, a sorted joint omission follows. Project the sequence from M to M[A] just constructed across M ↠ N, one marked step at a time using [Mark.project](../formal/FrontierResearch/ResidualCallCross.lean). Ordinary subject reduction allows every projection. Carry the sorting from N along the projected steps. The result reduces from M[A] and N, as required. This extension even permits the initial sequence to use newly created positions, provided Returns holds at each in its then-current scope.

For unconditional examples, deletions work by test five. So do positions with closed normal annotation. It stays fixed under all instances, so at an R-typed instance the operand has the annotation exactly by inversion and the contractum takes the required assignment by exact substitution. These classes can be combined with each other and with [the simple annotation test](2026-12-15-naming-terms-in-a-proof.md#fifth-test-all-simple-inputs-work) in any order. The hypothesis is on only one difference of the two developments. A shared selected contraction can have any dependent domain.

### Lean test through standard input

Does projection still detect a failing instance on the **chosen path**, for an arbitrary number of changes of origin, when omissions on the two resulting terms are required simultaneously? The following test passed through `lake env lean --stdin` in `formal/` with the pinned Lean 4.33.1 and one thread, on the local library at 560b2fc. The two equations assert agreement of renamings, which can test omission by differing at just the indicated free variable. Only the other branch needs a sorted endpoint. The conclusion gives the specified sort and both agreements at a common reduct, or a C112 failure at a listed source.

```lean
import FrontierResearch.ResidualCallFailure
import FrontierResearch.ResidualCallCross
import FrontierResearch.Thin

namespace FrontierResearch.ResidualCall
open Tm
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
    {m n b T : Tm S} {s : S} {ρ τ ι κ : Nat → Nat}

inductive Moves (P : Spec S) (Γ : List (Tm S)) :
    List (Source S) → Tm S → Tm S → Prop
  | done (t) : Moves P Γ [] t t
  | step {H hs x y z} : Mark P H Γ x y → Moves P Γ hs y z →
      Moves P Γ (H :: hs) x z

theorem jointOmission {hs} (path : Moves P Γ hs m n) (start : D P Γ m T)
    (left : n.ren ρ = n.ren τ) (branch : Red m b)
    (right : b.ren ι = b.ren κ) (sorted : R P Γ b (sort s)) :
    (∃ H ∈ hs, Failure P H) ∨
      ∃ w, Red n w ∧ Red b w ∧ R P Γ w (sort s) ∧
        w.ren ρ = w.ren τ ∧ w.ren ι = w.ren κ := by
  induction path generalizing b with
  | done =>
    exact .inr ⟨_, branch, .refl, sorted, Thin.through branch left, right⟩
  | @step H hs x y z mark more ih =>
    by_cases ok : Returns P H
    · obtain ⟨t, image, to_t⟩ := mark.project branch start
      rcases ih (Subject.reduction start mark.red) left to_t
          (Thin.through image.red right) (keepSort ok sorted image) with
        ⟨G, mem, loss⟩ | ⟨w, nw, tw, typing, l, r⟩
      · exact .inl ⟨G, List.mem_cons_of_mem H mem, loss⟩
      · exact .inr ⟨w, nw, image.red.trans tw, typing, l, r⟩
    · exact .inl ⟨H, List.mem_cons_self, fail ok⟩

#print axioms jointOmission
end FrontierResearch.ResidualCall
```

The dependency report contained only `propext`, `Classical.choice` and `Quot.sound`. This was a transient test of that implication. The construction of the initial list from selected syntax, the finite bounds and the conditional examples above are informal proofs. No formal library changes were made.

## Interpretation and next question

The three- and five-step bounds are unconditional. The constructions showing the cost of increasing them assume failure of the corresponding historical EP. The sixteen-vertex construction has seven successful vertices (at least one intact argument) and nine vertices without R typing under that assumption. Its use of disjoint calls by itself is already familiar from C067. Here the two calls have one fixed closed normal operand, and the domains, their reductions and the individual call typings persist. Unlike C067 the written operand is accepted by first reducing the assigned input type. The conditional example and the bounds concern **open** subjects in R-valid contexts.

The positive result on partial developments explains a limitation of these finite examples. At the apparent identities in test three the annotation X can specialize to U in the hidden computation. At the disjoint calls in test seven normalizing both annotations keeps their literal sorts but discards the information needed at f. The normal [two-branch display](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation) has not been obtained by any of these constructions. Neither has a term passing the [paired-binder countertest](2026-12-14-head-test-limit.md). Historical EP and Six remain open. The [printed rule](../research/claims/C001.md) is refuted separately.

The remaining question is whether the type carried by an evaluated predicate f can avoid every sorted reduct even when **all** of the products visible at the two inputs have sorted reducts. A positive proof has to use information about f or its hidden assignment. Any further restriction on the possible upward closed families of test three would already have to explain why the C089 failure used to build f is impossible.

Independent static review covered the pattern of all subsets, the nine- and sixteen-vertex graphs, the length bounds, the change from H(a) to H(q) and the use of Mark. The argument at a used binder was clarified to require independence of the declarations whose scopes actually contain the redex. In the common assignment for successful lambdas in test three the initial q calls must be contracted too, since some may already have been consumed.
