# An infinite forced path must repeatedly pass a hidden product

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Replay](../experiments/route-a-closure/specialize.py) · Informal. Historical EP open.

Here are two necessary conditions for [the infinite-path attack](route-a-transition.md#search-for-an-infinite-path) on EP. The actual evaluation must repeatedly pass a whole h application through a variable. Separately, no finite family of convertible presentations can collectively have products already written at all sufficiently late indices. The second test rules out two infinite typed recursions below. Neither condition is claimed for an arbitrary failure of EP.

## Test and first falsifier

Use [D and R](../research/problem.md). Start with the one-sort system or the universal specification of [C068](../research/claims/C068.md), with distinguished e. Add fresh r,q and only r:r, (e,e,q), (r,q,e). In a fixed context with h:ΠT:e.T, a move takes the **first weak-head product** and continues under the two binders at Z.

    M ⇝* Πk:K. k (λd:r.h Z)    ↦    Z

No internal steps are allowed to obtain the pattern. An infinite path from an ordinarily sorted M refutes EP by [strict descent](route-a-transition.md#search-for-an-infinite-path). Only products have sort q. No axiom starts or ends at q. A declaration or [application result](../research/claims/C019.md#1-applications) convertible to q would sort q by ordinary correctness and subject reduction, and a lambda requires a product type. Both endings on the first product require the exact R sort. Any R proof there would need a strictly smaller proof of a q-sorted reduct of Z at the lambda. Every such product lies below Z's first product, whose variable heads and lambda persist. Repeat in the subproof. The rule for r forces q, and lookup of h forces the assignment to reduce from Z.

It is tempting to count the written h applications. In fact **one occurrence can supply any finite number of moves**, even if its argument already exposes a product in the source. In the three-sort table put

    S = ΠA:e. A → e             P(A,v) = Πk:(A→e). k v
    End = λA:e.λv:A. P(A,v)
    Direct = λc:S.λA:e.λv:A. c (r→P(A,v)) (λd:r.h P(A,v)).

Both e and q sort P. Thus End:S and Direct:S→S in R. Use (λf:S→S. fⁿ End) Direct e e with fⁿ denoting n nested applications. Each call updates the state (A,v) to (r→P(A,v), λd:r.h P(A,v)). After n updates End exposes the last P. The moves traverse the stored states in reverse and stop at P(e,e). Every exposed P has R sorts e and q. The repeated source location alone cannot certify failure.

## What must recur

A **source** expression is a particular occurrence of syntax in the initial M, in its original lexical context. Say it **shows a product** if weak-head evaluation reaches one with its parameters still variables. Use the same terminology for a lambda. A variable head can have zero or more arguments. None of the results requires deciding divergence.

Suppose an infinite path starts at an ordinarily sorted M. Then infinitely many moves have the following joint features.

1. The lambda in the pattern comes from a source **λd:L.z with variable body**. The whole h Z came from a separate source **argument** p V, with p a variable. Its argument V does not show a product. Even after following parameters returned without arguments, we must encounter a source expression whose head is a **supplied variable applied to at least one argument**.
2. In passing p V to z, possibly through aliases, some source application F a has a variable at the weak head of F and a domain which cannot show a product before substitution. Yet the lambda actually receiving a has a source annotation that already shows a product.
3. A stronger version allows switching which infinite path to follow. At infinitely many of the moves above, **none** of the already product-showing declarations in this chain, instantiated as at the call, has an infinite path. Each is convertible to Z, yet Z cannot reduce to it. In particular the argument h Z cannot be assigned that written instance in R by lookup and reduction.

Items 1 and 2 hold on the original run. For item 3 one keeps the infinite continuation of a supplied declaration whenever available, as specified below. The first product at a declaration can hide a move under a redex, even if every common reduct with Z supports infinitely many moves.

## Following unevaluated arguments

Use ordinary call-by-name evaluation. A closure is a source occurrence and an environment. On application save the argument closure. When consuming it at a lambda record the argument, the source function it came with and the binder annotation in the receiving environment. Bind the parameter to that record. Number these events in order. A closure's height is the greatest event number in its environment, or zero. The argument and annotation in a record have strictly smaller heights than the record's number. Variables retained under products and lambdas just refer to fresh variables, with no new event.

Reading back means capture-free substitution, without reducing the images. This gives precisely weak-head evaluation. Pushing an argument decomposes an application, lookup leaves readback unchanged and consuming a binder performs one head contraction. The environments are D-typed. At a contraction, inversion of the application and lambda typings gives the argument an assignment convertible to the instantiated annotation. That annotation is sorted, so ordinary conversion licenses the binding. This works with pending arguments and with fresh variables kept in scope. No R preservation is used.

After exposing a product read its body, following only variable lookups. The body k (...) cannot come from a parameter outside the product since it mentions fresh k. Locate the lambda and follow any aliases from its body to the written application p V that reads back to h Z. Its function must be a variable since substitution alone produces h. The next closure is V in that environment. If its open head computation ends in a lone variable, replace it by the recorded argument for that variable and repeat. Heights strictly decrease on these replacements. This skips only initial head steps of Z and lookups. A bare retained variable is impossible since the next product exists. Thus the resulting closure either shows a product or stops on a variable with a nonempty argument list. In the latter case the supplied function must expose a lambda.

**Why an open lambda forces exposure.** In any open configuration with D typing, suppose λd:L.p V reads back as λd:r.h Z. Its domain sort must be r by typed substitution and the single axiom for r. Thus p V has an assignment sorted at q, necessarily a product. This uses the sole rule starting with r. Take its actual application premises with p:Πt:A.B. The expression B[V/t] exposes a product by conversion and head standardization. But after inserting the environment σ, Bσ is convertible to t by lookup of h and product injectivity. Both premises matter. For B = g t, supplying the identity makes Bσ ≡ t without B ≡ t. With both premises V already shows a product. Indeed run B with t free. Its instantiated computation at V alone reaches a product, so the open run must reach a product or stop at t with pending arguments, possibly none. A product cannot specialize to t. At t, specializing the other variables leaves t rigid, hence there are no pending arguments. So B reduces to t.

## Why older arguments cannot sustain the path

Record the closures C₀,C₁,… at the starts of successive moves after skipping lone variables. Include M as the first. A position is identified by its path in the fixed source, even if the same expression appears twice. Here is the key restriction for **every finite interval**.

> If Cᵢ shows a product, all later occurrences up to but excluding the first closure of height strictly below Cᵢ are proper source descendants of Cᵢ.

Replay symbolically from Cᵢ leaving its environment as variables. The first product is available before supplying this environment. Its evaluation therefore follows exactly the same steps, with internal bindings made from proper subterms. Keep replaying with that **same** outer environment unsupplied.

* When the symbolic product body already has the lambda and the application p V, the previous argument proves that the symbolic V shows a product. This applies to the open expression after internal substitutions. The marker variable may itself still be awaiting h. Skipping bare variables in the actual run cannot cross into the outer environment here. Otherwise the symbolic computation of V would have stopped on that variable. Also, a function supplied from outside cannot be needed on the symbolic head run to a product, since that would stop the open run on a variable with pending arguments. Thus we stay at a proper source descendant and can replay another product.
* Otherwise either the whole lambda or the whole h Z came from an image of that outer environment. Indeed k is fresh and the product body cannot be supplied. In either case the next V and its environment were stored before that outer binding, possibly through more lookups. Even if the image supplies the lambda, its fresh d causes no new event. This gives a strictly smaller height.

If only finitely many Cᵢ stopped on applied variables, take a tail of product-showing closures. Choose a minimum height in this tail. Every later occurrence must be strictly inside that one, regardless of any increases in height. Repeat on the remaining tail. This gives an infinite strict descent through a finite syntax tree. Thus the applied-variable case recurs infinitely often.

**Reading the transfer.** On a move leading to a stop at an applied variable, the original p V cannot have been the written body of the lambda, by the open-lambda argument. So the written body is a variable z, and p V entered as an actual argument. The declaration of z already shows a product because its source use requires an assignment of sort q. The assigned type of p V in its own source application cannot show a product. Otherwise the same argument with B[V/t] forces V to show one. All intervening aliases are passed as variables. Take the first receiving binder in this chain whose own annotation shows a product. Its incoming argument has no product-showing assignment there, by the preceding observation or variable lookup. The function F at the sending site cannot expose a lambda in the source. That same lambda would receive the argument after specialization, and its exposed annotation would already show a product by substitution. Ordinary subject reduction and product injectivity would force the incoming domain to show one too. The open head must therefore be a variable which is supplied a function.

## What the written declarations can and cannot tell us

**Switching.** Keep a path with an infinite continuation. Inspect the records from z to h Z at each move. Only switch to a source annotation that shows a product **and independently admits infinitely many literal moves in its captured environment**. Take the first such record if one exists. Otherwise continue at Z, known to admit infinitely many moves. This is an existence argument. The new continuation need not be a suffix of the original path. Its starting term is D-sorted and convertible to Z by lookup and the argument typings along the aliases.

The interval proof still applies. A chosen record made during symbolic replay contributes a proper subterm showing a product. A record reached in the outside environment or its images has an older annotation. Therefore the applied-variable case still recurs infinitely often. At each such move no switch was possible. At such a move Z has infinitely many moves and each eligible written product instance B has only finitely many moves. **If Z ↠ B**, [forward persistence](route-a-functions.md#a-finite-test-at-the-first-product) gives every finite prefix length on B, hence an infinite path since the move is deterministic. This contradiction excludes Z ↠ B. No step reasons backwards from a reduct, or transfers infinitude across mere conversion.

**A terminating comparison.** Instead always go to z's own declaration when the source lambda body is a variable. Use V when the source body is p V. After the first product every selected closure shows a product in its source, by lookup or the open-lambda argument. The interval proof therefore forces this comparison to stop at a product with no literal move. If the original path goes further, this product is convertible to a marker and must hide an internal redex. Indeed, while both move, convertible products with rigid k, λ and h give convertible children by projection of a common reduct. The comparison length does not bound the original length.

## Even repeated failures of exact assignment can be harmless

Use P, S and End above. Replace the body of Direct under c,A,v by

    Send = λg:(e→e).λf:(g e→e). f (h (g e))
    Recv = λz:B. c (r→B) (λd:r.z)
    Send (λ_:e.P(A,v)) Recv.

The hidden case takes B = P(A,v). The cast case takes B = Πk:(A→e). (λ_:e.k v) e. The bare case uses B = P and instead sends (λT:e.λf:(T→e). f (h T)) P to Recv, so skipping a lone T suffices.

The supplied argument in the cast case is h Z where Z = (λ_:e.P) e. Its written open argument g e reaches a product only with g supplied. B and Z each contract to P. Neither reduces to the other. B is a product forever and Z's first product has rigid body head k. B itself has no move. Thus even at the first product of a chain of n casts we have a literal λd:r.h Z, a hidden application, a transfer from f to a product-showing declaration and a failed exact assignment at B. All n transfers can use the same written send and receive.

Yet the open operation has R type S→S. Send checks at its written domains. Both choices of B have R sorts e and q, so Recv accepts z and the assignments at the final application join by reducing the two domains to P. For the actual moves induct on updates, keeping A:e in R and v at **some** R assignment convertible to A. This suffices to apply k by joining. Thus P and B have both sorts. The new v is λd:r.h Z. Reduce the assignment Z to P, use P:q and introduce at r→P, convertible to the new A = r→B. The bare and direct operations use P directly. This proves the exact R sort at every exposed product even for mixtures of arbitrary finite length. Even v initially equal to the [divergent identity loop](2026-12-14-loop-body.md#controls-and-boundary) works. Each P keeps v under a rigid head.

Two more receivers abstract a fresh function j before z. Use B = Πk:(A→e).j k and supply j = λk:(A→e).k v, or B = Πk:(A→e).k (j e) and supply j = λ_:e.v. In the first case j:(A→e)→e, in the second j:e→A. Both open products have sorts e,q. After supplying j a single step gives P in the body or in its argument. The same R join works. In all three delayed cases the always-switch comparison stops after one move on n repetitions, however large n is.

## An independent exclusion in the whole conversion class

For a raw comparison allow **internal** steps in this exact order. Expose the first product, take its body to weak head k W, take W to weak head λd:L.t with L ≡ r, then take t to weak head h N. Continue at N, **without taking any step on N first**. The bodies may mention earlier binders. A literal path is a special case.

**Test.** Suppose S has an infinite literal path. Start this comparison from any finite list of terms convertible to S, including S. Then there are infinitely many common indices at which **none** of the current terms is syntactically a product. Thus even a single comparison that is eventually always at products excludes a literal infinite path in its entire conversion class.

* Existence of these comparisons follows by confluence and [head standardization](../research/claims/C029.md#3-reaching-the-product-despite-arbitrary-extra-steps). Its matching proof works also at a lambda or a variable head with one argument. In the last case matching the application forces matching the head variable after initial head steps. Projecting a common reduct through the four heads gives convertibility of the next terms.
* Suppose some product is present at every index of a tail. Join that finite list **once**, at the start of the tail. The join is a product. Since the literal path also reduces to this join, [head factorization](../research/claims/C038.md#1-the-descent-test) forces it to have the literal pattern. Project from every comparison to this same join, first at the product, then at k W, the lambda and h N. Each target has no head step, so the same factorization applies. The argument of h in the join is a common reduct of all the next terms. It is a proper subterm. At least one next term in the list is a product by the tail assumption, so their common reduct is a product too. Repeat without rejoining. This contradicts finite size.

**Falsifier for the order.** Take raw F = λx:e.Πk:e.k (λd:r.h (x x)). The call F F has a literal infinite path. If we first unfold its copy *inside* h, we can report a product at every next index, giving a false exclusion. The loop itself is untypable since x:e cannot be applied.

### Two infinite internal paths in the three-sort table

Adapt the [paired construction](../formal/FrontierResearch/ExtraArgument/Literal/README.md#paired-construction). Here are the two pairs of output types and values for the recursive call T:e, b:C(T). Write N for the current product, F for the new type and G for the new value.

    C(T) = T→e    N(T,b) = Πk:T.b k       F = (r→N(T,b))→e    G = λk:F.k (λd:r.h N(T,b))
    C(T) = T      N(T,b) = Πk:(T→e).k b   F = r→N(T,b)        G = λd:r.h N(T,b)

In both rows N:e,q, F:e and G:C(F), directly in R. In the linked notation keep Δ, put δ = λx x′.λa:Δ x x′.Πc c′.C(a c c′), and use F,G in place of the last bodies of h₀,h₀′, with T,b the two inner calls there. Distinguish the fixed free h from local names in the paired construction. In row two δ ends at a c c′ itself. The formal theorem covers only the original handlers.

The ordinary typing calculation up to T:e is unchanged. Specifically c′ Δ δ u v has type δ (d x) (d′ x x′) (c Δ δ u v). Applying the two shifted arguments gives b:C(T) by this row's δ. Thus the first handler has J Δ δ and the second has J′ Δ δ h₀, since h₀ x x′ u v c c′ contracts to F. The initial calls T₀,b₀ consequently have types e,C(T₀). The [recurrence proof](../formal/FrontierResearch/ExtraArgument/Literal/README.md#recurrences) still works since F,G ignore the two shifted indices. The calls Tᵢ,bᵢ reach F,G at Tᵢ₊₁,bᵢ₊₁ by head steps.

Each Nᵢ = N(Tᵢ,bᵢ) therefore has an internal move to the **written product** Nᵢ₊₁. In row one it takes head steps in bᵢ k. In row two it takes them in the argument bᵢ of k. Both first products lack a literal move. Ordinary typing continues by subject reduction and inversion at h. The test excludes every convertible starting point from the literal attack, even after arbitrary precomputation. This exclusion is raw. It needs no claim about R subject reduction or R typings of the recursive calls.

## Where the ordinary proof must call a function

Start with any finite D proof at M with an infinite literal path. Make lookup explicit, pushing weakening to leaves by renaming. At each lambda introduction keep the two formation premises for its product, stripping conversions by generation. This is a finite proof tree. Use the source and environment machine on occurrences in this **whole tree**, including the auxiliary typings.

Follow the internal comparison above with **one change**. When W exposes λd:L.t, continue from the codomain B in the original introduction proof of that lambda, in the captured environment with d retained. Its domain L reduces to r, so the original domain sorting uses r by typed substitution, subject reduction and r's unique axiom. Thus B:q and B itself is a written product. Its sorting is a proper subproof of the introduction.

At each index the chosen product is convertible to the corresponding term on the infinite path. Indeed, starting at convertible terms gives t ≡ h Z by confluence as above. In the comparison context t has the instantiated B as type. Reduce t to a common reduct h Z′ and use ordinary subject reduction, application inversion, lookup of h and product injectivity. Then instantiated B ≡ Z′ ≡ Z. This needs no typing of the original Z in the comparison context. It only compares raw terms under corresponding names. The preceding finite-join test cannot project through this change of assignment.

**Necessary calls.** Infinitely often, computing the product body to k W or W to a lambda must use an external parameter with **at least one pending argument**. Test a computation by leaving its starting environment as variables, retaining k. A stop on a supplied head with pending arguments needs a function. A lone supplied variable with no pending arguments instead transfers to its stored argument and restarts this test there, before taking further steps. At k W restart on the saved argument W. Stop at λ and pass to B without evaluating t.

Otherwise start just after the last such call at the next written product. Each open segment succeeds or ends on a lone variable. A rigid stop incompatible with the target cannot specialize to it. At a body stop on an applied external parameter, even a supplied k head is impossible since the starting environment predates fresh k. At least one pending argument would have to contain k.

Use the interval proof on segment starts. Until a transfer into the starting environment, head steps use only that subtree, including any new argument records. The argument at a k exit is from a proper application subproof, even when it is a variable. The codomain at a lambda exit is from a proper formation subproof. The first transfer out on a lone variable gives a segment start of strictly smaller height before any more steps. Taking successive tail minima again contradicts finiteness of the tree. The paired examples show why mere internal moves would be insufficient.

## Checks

Run `python3.12 -B experiments/route-a-closure/specialize.py` with Python 3.12.5. The deterministic replay compares closure evaluation with two substitutions on all 340 nonempty words of length ≤4 in direct, bare, hidden and cast. All initial calls checked at e, all products at e and q. Of 1,252 moves, 626 needed an applied variable, including 313 casts. The comparison stops early on 180 words. Each visible start is checked up to the first older closure. Three extra runs supply h and r via variables and include six visits inside a productive start before any drop. Two runs check switching to the receiver eight times. Four divergent seeds were tested for one update. Four length-200 runs check origins and intervals only, without expanding the exponential products or checking their types.

All 39 nonempty words through length three in the three delayed operations also pass, with 34 steps of each kind and comparison length one. For the paired examples the [original replay](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/de3965e86f3bb96471caac2a48f637fdcc7c144b) checked N,F,G in the open context and ten raw moves per row, keeping closed definitions opaque. Two substitution engines now agree on the moves. The [raw evaluator](../experiments/extra-argument/literal/probe.py) allows 64 steps per phase.

**Checking the linked terms.** A separate R check expands 18 closed definitions on demand, checking each in order using only earlier names. It uses the row's own δ. Swapping δ preserves the raw trace but breaks this check in both directions. In row one b can no longer be applied. In row two the domain of k no longer matches b.

The check uses up to 256 iterations per head exposure. At application, equal terms or matching heads with recursively joinable components give a common reduct. Reduce only the two assigned domains to it. At λ recheck the formation of the actual introduction type. Products use (e,e,e) and also admit q in this case. For a domain sorted at r the checker requires a written product codomain itself formed on e,e and uses (r,q,e). Rejection by this restricted procedure alone is inconclusive.

**Direct R proofs at e and q** checked for Nᵢ and the product after the internal move, in both rows. The default tests indices 0–2 (12 products). From `experiments/route-a-closure/`, run `python3.12 -B -c 'from specialize import paired_controls; print(paired_controls(10, 10))'` to check 0–9 (40 products). Neither the counts nor the Python checker certify infinity.

A length-six hidden run exhausted 20,000 queries. At 80,000 with five candidate assignments per lambda it checks both with and without switching. The three extra runs allow 120,000 queries and 64 assignments, since exposing the first product can already take more than five steps. Head bounds are 5,000 machine iterations per product and 128 contractions in the separate replay. A limit gives no exclusion.

**Open.** Can a finite D program produce the required transfers indefinitely while the arguments at h still require head computation infinitely often in every convertible presentation?
