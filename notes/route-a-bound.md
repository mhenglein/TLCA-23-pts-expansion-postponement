# What a one-step join tells us about the two endings

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Tests](../experiments/route-a-closure/bound.py) · Informal. [Historical EP](../research/problem.md) is open.

**A fixed test for the full problem.** Take two R-sorted expressions differing only in the name of a free variable used once in one annotation. Their annotations normalize to the same type in two steps. Both expressions erase the variable in the same root step. For the family below, universal EP is equivalent to always finding **any R-typable common reduct**. This removes the need to compare unrelated computations. The remaining question is whether the variable can always be dropped while keeping an R typing.

**Search consequence.** No computable step bound covers all reachable exact assignments even in ★ on positive historical inputs. The bound needed for EP concerns the first *usable body type* at a lambda. Three tests on the same ordinary input below distinguish that bound, a bound requiring a sorted common reduct and a bound for an exact answer.

## First falsification

Use [reduction-only typing R](../research/problem.md) with e:e and (e,e,e). Put L(a) = (λ_:e.e) a, C = e→e and I = λx:e.x. For the [Church numerals](route-a-data.md#a-computation-that-keeps-its-input-until-it-stops) take

    k : Πn:N. e → L(n e I e)      f = k n̄      m = λd:e.f d      T = e → L(e).

Both subjects have the R assignment e → L(n̄ e I e). It and the R-sorted T reach C in one step apiece. Reaching T from that assignment takes at least n+3 steps. Keep the outer eraser. All three numeral binders must contract and each of the n identity calls must contract, even if reduced under the last binder. Replacing n e I e by C blocks the exact route entirely. Expansion still works.

## One occurrence in one annotation

Use [C106](../research/claims/C106.md) and [the product marker](route-a-data.md#what-a-failed-predicate-would-give). Assume just v:D₀ ⊢R t(v):e and the two clauses on e above.

    J  = ΠX:e. ΠF:X→e. Πx:X. F x        J′ replaces x in F x by (λy:X.y) x
    D₀ = J→J′          Y = J→J          i = λs:J.s          j = (λv:D₀.v) i
    b(v) = Πz:(e→e). z t(v)            c = b(i)            c₀ = b(j)

Write OK when t(i) has a reduct of R sort e. We have i:Y, j:D₀ and c₀:e in R, with c₀ ↠ c. OK is equivalent to c having a reduct of any R type, by product inversion and the normal domain of z. A positive answer gives a reduct of c of sort e. By [C106](../research/claims/C106.md#a-single-development), if EP fails, an instance without OK exists. Restrict to the finite support of its proof as in the marker argument. Conversely t(i) has ordinary sort e, so EP implies OK. This works for universal EP, and separately in ★.

For any input a in a valid context, choose binders fresh for a. The entire expression M has only h free.

    Zₐ(X,x) = (λk:e→X.k a) (λ_:e.x)
    Jₐ = ΠX:e. ΠF:X→e. Πx:X. F (Zₐ(X,x))         Aₐ = J→Jₐ
    F₀ = λv:D₀. e→b(v)
    M(h) = Πs:J. Πp:((e→c₀)→e). p (λu:e.h s D₀ F₀ i e)
    G(a) = (λh:Aₐ.M(h)) i                → M(i).

For a:e in R, Aₐ:e by formation. At X=D₀, x=i, the actual λ_:e.i has type e→Y. Reduce only the input of (e→D₀)→D₀ to obtain Zₐ(D₀,i):D₀. Under h:Aₐ the call in M has assignment b(Zₐ(D₀,i)), sorted by exact substitution. Introduce the lambda and join its assignment with e→c₀ through e→c to apply p. This gives M(h):e, then G(a):e since Aₐ reduces to Y.

**Check every stop.** M(i) has an R-typable reduct iff OK, as does M(h) under h:Y. In fact OK gives both terms R sort e as written. In either call, the operator i s or h s has assignment J. The rest of the spine gives c, so use an R-sorted reduct of c to introduce the lambda and join with e→c₀.

For necessity invert the two products and the rigid application of p in any typed reduct. Introduction forces an R-sorted assignment of the inner call. Every assignment of every reduct of that call reduces from c. Indeed i s can only stay or become s, and h s stays neutral. All three have only J. Successive product projections give assignments below F₀ i after the next three arguments, even when those arguments were reduced first. The first product of F₀ i is e→c. By [factorization](../research/claims/C038.md#1-the-descent-test) the final argument therefore gives only reducts of c. [Drop](../formal/FrontierResearch/Thin.lean#L116-L133) the unused binders around the closed reduct.

Assume OK fails. A typed reduct of G(a) must retain the root, since contraction after any internal steps gives a reduct of M(i). As long as the root remains, the annotation can take only two steps outside a, first exposing (λ_:e.x) a and then x. If the annotation reached Y, the retained lambda would type a reduct of M(h) under h:Y. The only other possibilities inside Jₐ are

    Zₐ′(X,x)         or         (λ_:e.x) a′            with a ↠ a′.

In either case formation forces a′:e by inversion at the call using a′. Drop the extra binders. Reaching a′ takes at most as many steps as reaching the typed reduct. Conversely any such a′ suffices by reducing inside the annotation. Independently of OK, G(a) ↠ G(u) iff a ↠ u. A contracted root stays a product and a changed stage of the annotation cannot revert.

In the context of two distinct variables d:e,d′:e take G(d),G(d′) for each such t in each finite specification with the stated clauses. They differ only by that one variable. A common reduct contains neither name. Thus in the negative case none has an R type. In the positive case the single common step to M(i) works. This proves the test above.

## One judgment with three different decision problems

Use the [typed clock and retention proof](route-a-data.md#a-computation-that-keeps-its-input-until-it-stops). S(p,a) has R sort e if a does. It reaches e if machine p halts on its own index. Otherwise every reduct of S(p,x) retains the free x. For an input which is a closed product, every reduct retains a reduct of that product. No marked product can supply a lambda. The copy projection in that proof costs at most one step per contraction. Here c and C are both closed products, even when OK holds.

    P(a,b,z) = a → b → L(z)
    W(p,q,r) = (λv:D₀. Πd:e. G(P(S(p,b(v)), S(q,d), S(r,C)))) i
    k : Πp:N. Πq:N. Πr:N. W(p,q,r)
    f = k p̄ q̄ r̄             m = λd:e.f d            T = e → G(P(e,e,e)).

The declaration and T are fixed and R-sorted at e. In W use b(v):e before supplying i by the same input reduction as for j. The subjects are normal. Write W for the numeral instance. We have f:W in R. One step exposes

    U = Πd:e.G(P(S(p̄,c), S(q̄,d), S(r̄,C))).

Both U and T step to e→M(i) by erasing the annotation. Hence f always has the final expansion to T. Also m:T in ordinary typing, uniformly. Ordinary subject reduction sorts U, then introduce m at U and convert to T. In R every assignment of f reduces from W by lookup and product inversion. Every assignment of f d reduces from the body of U by first-product factorization. Every reduct of this body is available as an assignment, with no formation check yet. Hence every assignment of m reduces from U.

| Test on m at T | Exact condition |
|---|---|
| Direct R assignment | p, q and r halt |
| Final expansion with the extra demand that the common assignment has an R sort | OK or both p and q halt |
| Either historical ending | OK or p halts |

* **Direct.** U must reduce to T. By the directed test on G all three clocks must reduce to e. For the last clock the outer L must stay to reach L(e). Retention excludes e for each nonhalting input. Conversely use the exact codomain of T to introduce m.
* **Sorted common assignment.** If p and q halt, use e→G(P′) with P′ = e→e→e, reducing L on both sides. If OK holds use e→M(i). Otherwise a sorted common assignment gives a typed reduct of the body of U with no free d, since the codomain of T ignores d. The annotation test forces a reduct of the whole P inside it. Its first domain must type, impossible for nonhalting p by retention of a reduct of c and thinning. Its second domain cannot retain d, so q halts.
* **Historical.** In any typing of m the introduction must first sort a reduct of the body of U. The first-domain argument still forces p to halt unless OK holds. If p halts, introduce at Πd:e.G(P(e,S(q̄,d),S(r̄,C))). This is sorted even when q never halts. **After introduction**, contract the root of G inside the assignment, erasing the whole annotation including d. Expand from e→M(i) to T. Only T needs a sorting at this last step. When OK holds, reduce the body's assignment to M(i) before introducing.

Thus even with a fixed normal subject pattern and a known short join, exact reachability can encode halting in ★. Take t(v)=e and fix p,q to halt. In the instance without OK supplied by EP failure, fix q to diverge instead. Every positive instance then needs the last expansion through an **unsorted** common assignment. A computable bound on the length from the body of U to the first usable introduction type on positive instances would decide halting. Follow the retained first domain to project a path of at most that length erasing x from S(p̄,x), and search the finite tree to that depth. Retention excludes such erasure for a nonhalting p. If OK holds, one step to M(i) always suffices. This is a conditional obstruction. We have no negative t and no unconditional bound for this last test.

## Forcing an entire argument to survive

Here is an alternative proof of the clock property for the three tests. It works with arbitrary open inputs, even functions. No special factorization of the recursive supply is needed.

**Raw criterion.** Count the applications on the left edge of a term, so f u v has at least two. Write B(a) for capture-free substitution for free x in B(x). Suppose B(x) has reducts U x with this count unbounded. Then for every a, every reduct of B(a) contains a whole reduct of a, up to shifts under binders.

* A [parallel round](../formal/FrontierResearch/Beta.lean#L103-L110) can remove at most one application on that edge. Only the innermost application there can have a literal lambda as function. The others use congruence, keeping the last argument up to reduction. There is no such bound for arbitrary nesting. Even six nested erasers L can disappear together.
* Suppose first that each reduct of a contains a fresh free y. For any k-round path from B(a), choose a reduct U[a/x] a of depth greater than k by substitution. [Tile the parallel diamonds](../formal/FrontierResearch/Beta.lean#L212-L218) to a common reduct, using k rounds from this deep term. Its last argument must still be a reduct of a, hence contains y. A reduction cannot add free names, so the original k-round endpoint contains y.
* For general a mark each inserted copy. Keep the mark on any internal reduct, even after a step at its root. External steps transport, copy or erase whole marks. If a marked lambda is applied across its boundary, drop that mark on contraction. Marks remain disjoint. Fresh binders avoid the free names of a, so substituting at such a binder cannot insert anything into a mark.
* Simulate each marked u by λz:y.u z with fresh z,y. Internal steps occur in u, external steps transport the wrappers, and a boundary contraction takes two steps, first removing the wrapper. If no whole mark remained, this would give a y-free reduct of B(λz:y.a z). But every reduct of the wrapper retains y in its annotation. Apply the previous case. This simulation uses only raw syntax.

**Typed clock.** Keep the [original Boolean computation test H](route-a-data.md#a-computation-that-keeps-its-input-until-it-stops). Put K = ΠX:e.X→X, l = λX:e.λz:X.z. Use the [C018 loop](../research/claims/C018.md#a-loop-with-a-visible-identity) at N→N→K→C with

    F(g) = λp:N.λn:N.λu:K.λa:e. H p n e e (u C (g p (succ n) (u K l)) a)
    Wⱼ ↠ F(Wⱼ₊₁)                 S(p,a) = W₀ p 0̄ l a.

The new result type is closed, normal and sorted at e. The same loop typing applies since u K l has type K and u C consumes the next partial call of type C. Set u₀=l, uⱼ₊₁=uⱼ K l. Each uⱼ reduces to l. Use a numeral for p and normalize the counter to the next numeral between calls. On a false test, reduce the selector alone, reaching

    uⱼ C (Wⱼ₊₁ p (succ n) uⱼ₊₁) a .

Keep uⱼ₊₁ untouched in the argument. The left edge has length 2j+3. Reducing the leading identities gives the next call. Thus perpetual false tests give the raw criterion with a=x, and a first true test gives e. This proves retention also for this choice of S. For the step bound itself, project copies of the closed product c to x as [before](route-a-data.md#a-computation-that-keeps-its-input-until-it-stops).

**The 27 bounded prefixes.** For the original clock used in the experiment, all 27 have r=0. The control H 0̄ n e e x reaches x in 12 head steps for arbitrary n,x. Its zero test selects false without inspecting n. [C018](../research/claims/C018.md#a-loop-with-a-visible-identity) exposes the handler in 6+2j steps including its application to the next call. The three clock binders and these 12 steps take Wⱼ 0̄ n C to Wⱼ₊₁ 0̄ (succ n) C in 21+2j head steps total. Iteration is infinite. By [head simulation](../research/claims/C029.md#3-reaching-the-product-despite-arbitrary-extra-steps) a reduction to e would give a finite head path to e. In the simulation the only final match for e after initial head steps is e itself. So the third clock blocks the exact answer on all 27. Their final expansions work.

## Checks and limits

Run `python3.12 -B experiments/route-a-closure/bound.py` (Python 3.12.5, deterministic).

* Two steppers and complete finite assignment sets check the first example for n = 0…16 and both expansion-only controls. On 310 raw inputs through five nodes, every one of 954 annotation states matched the three displayed possibilities, counting repetitions. In the t(v)=e control the two gates have 12 common reducts. Even an untypable input e e is discarded by the root, so such an input alone is no certificate.
* Reuse the [finite clock control](route-a-data.md#falsification) on nine positive predicates and four triples each. Both normal subjects have historical endings in every two-sort table with the two e clauses. Of 36 clock paths, nine reached the exact target. The 80-step search alone leaves 27 UNKNOWN. The open calculation above settles them separately. The control uses a finite stopping test. It does not run a universal halting predicate.
* At stages 0…5 check both clocks with the counter and last argument open. Over raw inputs through nine nodes check 268,104 parallel pairs, including reflexive ones. On templates through seven nodes with four replacements compare 28,065 one-step outputs against the wrapper simulation. Of these, 2,960 needed two steps. No typing premise in these raw checks.
* For the actual loss search use [C018](../research/claims/C018.md) at D₀→e. Under the recursive g and v:D₀ try the M pattern with v for h, a varying sort for the dummy domain, and g v, r→g v, g v→r or g v→g v in place of b(v), with the corresponding change to c₀. Plug in the loop once. Check the resulting predicate under v:D₀ first. Whenever it has R sort e, test G(d), then test the closed M(i) and the open M(h) under h:Y, both at e. At a literal target the two historical endings coincide.
* Use all 1,024 eligible two-sort tables and 1,024 cyclic samples each for three and four sorts from [hunt.py](../experiments/route-a-closure/hunt.py) (seed 230136 + number of sorts). An initial four-candidate limit per lambda left 50 predicate checks unresolved. At 16, all 36,864 trials finished, 35,140 met the premise and all 70,280 endpoint checks succeeded. Limits are 40,000 typing queries per predicate, 96 head steps in the batch checker, 24,000 nodes per bounded term and 5,000 states per finite cone.

No counterexample found. This does not exhaust predicates or larger tables. Can a single occurrence in this annotation be necessary for **every** R-typed reduct even when one raw contraction deletes it?
