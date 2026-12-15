# When can changing a function declaration destroy a typing?

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Checks](../experiments/route-a-closure/calls.py) · Informal, [historical EP](../research/problem.md) open

**A call on the changed function needs a later application on the same proof path to cause a failure.** That application can consume an intervening lambda. This bound concerns paths through the R proof, including proofs that the assigned products are sorted. It holds for the declaration change below. Testing just the case of one call and one substitution still suffices for the full problem.

## Which searches to skip

Use reduction-only R. Assume e:e and rules (p,e,e), (e,p,e) for each sort p. For closed W with an R sort and convertible closed c,c′ each of R type W, change just g:H(c) to g:H(c′), where

    P = W → e             H(u) = Πp:P. p u .

Arrows use unused binders. Use any R-valid target context, with all other declarations unchanged. In an R proof use lookup and axioms in context, pushing weakening to the leaves. Start a path at **each lookup of g**. Go up through assignment reductions, through the body premise of a lambda introduction and through the function premise of an application. Stop at any other edge. A lambda pushes a binder and an application pops it. A call on an empty stack uses g's own product. Count this as the first such call even if the subject has intervening redexes.

**Skip a proof if each path has at most one such call and every later pop has a normal current domain.** After the call push the written annotation at each lambda. At a pop remove the outermost product and substitute the written argument throughout the remaining domains. Test the removed domain for normality **after** earlier substitutions. Ignore reductions of assignments for this calculation. There is no bound on path length. Under this test the subject keeps an R assignment convertible to the old one, hence keeps each literal sort exactly. If there are no empty-stack calls the conclusion holds for any two convertible closed declarations of R sort e.

Induct on the proof, transferring all premises in the new valid context. The following invariant concerns the path reaching the current conclusion, if any.

* **Before the call.** With k pending binders the old assignment has k products ending in a reduct of H(c). Keep the exact k domains and use H(c′) at the end. At lookup take g's actual new declaration. This changes contexts and uses no R conversion. Copy assignment reductions in those k domains. A pop instantiates the same domains on both sides and leaves the closed tail alone. At a push first transfer the original product premise, which has product subject and no path reaching its conclusion. Use its domain sortings all the way down. Insert the closed H(c′) at e and form outwards by (p,e,e).
* **At the call.** Write m F for the application. The preceding invariant gives m:H(c′) exactly, even if m contains redexes. The old argument F had an assignment reducing from P, so the argument induction gives it a new one convertible to P. Join this assignment with P. Reduce only the input of m's assigned product to that join, giving m F : F c′. The old result reduces from F c by projection of the reductions inside H(c). Moreover F c′ has R sort e. Join F's new assignment with W→e, then reduce the assignment of c′ from W to the exposed domain.
* **After the call.** Keep a whole new product chain with k pending binders, each with its domain sorting, and a tail of R sort e **under those binders**. The new assignment is convertible to the old. Ignore assignment reductions. Each push takes its written domain sorting from the transferred product premise and uses (p,e,e). At a pop the chain already has a first product. Its domain is convertible to the one used in the old application by product injectivity. The transferred argument assignment therefore reduces to this normal domain. Apply and substitute exactly into every remaining sorting proof. This permits arbitrary dependencies. A first draft incorrectly removed a binder from the tail's context. The example F(y) below depends on y.
* **Off a path.** Keep the exact assignment. At any application off a path or before the call join the new argument assignment with the retained domain and reduce only those two, preserving the exact codomain. For every introduction transfer the product first to validate the new body context. Off a path the exact body assignment then licenses introduction. Product formation uses both inductions in order, reducing assignments convertible to literals to the literals themselves. Other lookups and axioms persist.

The pop proof also works with an explicit R typing of the argument at the actual domain. Normality of the argument alone gives no such typing. The test inspects all subproofs, including those of arguments, annotations and saved codomains.

## One call and one substitution suffice

Use [C106](../research/claims/C106.md) in Ω⁺ for universal EP or separately in ★ for EP there. Define closed terms with fresh binders.

    J′ = ΠT:e.Πf:(T→e).Πt:T.f ((λu:T.u) t)     J = ΠT:e.Πf:(T→e).Πt:T.f t
    D = J → J′          Y = J → J
    X = Y → e → D       W = Y → e → Y
    a = λt:Y.λr:e.t     j = (λv:X.v) a

D contracts to Y and X to W. We have a:W and j:X by reducing just the receiving domain. Thus j:W too. H(j) contracts once to the normal H(a).

Take y:D ⊢R b(y):e. Parentheses on b, B and F denote textual substitution. In the following display s:Y and g:H(c), with c = j or a.

    B(y) = b(y) → e
    F(y) = λv:X. B(v (v y e) B(y))
    M    = λd:e. (λy:D. g F(y)) s
    T    = e → B(j s e)

Under y:D the inner v accepts y by reducing its assignment to Y. Both v calls return D, so exact substitution gives F(y):X→e, hence F(y):P. In either context the body of M has R assignment F(s) c. Indeed g F(y) has assignment F(y) c of sort e and D reduces to the assignment of s. For c = j this gives

    F(s) j ↠ B(j (j s e) B(s)) ↠ B(j s e).

This calculation contracts the outer projection and keeps the inner one. Since j s e:D, exact substitution sorts the result. Thus M:T and T:e in R. This proof has one g lookup followed by the call, a push, an application to s and a push. No proof of a product uses g. Under H(a), ordinary conversion still gives M:T and T still has R sort e.

**First discard rule.** Even for an arbitrary F(y) of R type P under y:D, try to type a reduct of F(s) before searching the application. One such typing gives a sorted reduct of F(s) a by the argument for 2 ⇒ 3 below. This suffices for an R assignment to the unchanged M under H(a). Reduce its body assignment to that sorted reduct before introducing d. A failure of R inference here must defeat every such attempt.

**Pointwise test.** The following are equivalent.

1. Some reduct of b(s) has an R sort under s:Y.
2. Some reduct of F(s) has any R typing there.
3. Some reduct of F(s) a has an R sort there.
4. Under H(a) some reduct of M has any R typing.
5. Under H(a) the original M:T admits a historical ending.

For 1 ⇒ 2 reduce the inner B(s) alone to a term of sort e, using (p,e,e). Rebuild the two calls on v using s:Y. For 1 ⇒ 5 reduce the body assignment F(s) a to B(s) and then to that same sorted arrow. The target T reaches the corresponding product since j s e ↠ s. Use the last expansion. Clearly 5 ⇒ 4.

For 4 ⇒ 3 invert the outer introduction. Every assignment of any reduct of its body reduces from F(s) a. If the redex has contracted, use lookup of g and application. If retained, invert the inner introduction and use the same lookup under its possibly reduced binder, then instantiate at s. Remove d and g by [strengthening](../research/claims/C027.md). For 2 ⇒ 3, ordinary reduction and conversion give each reduct of F(s) ordinary type P. By [common domain](../research/claims/C029.md#2-carrying-the-remaining-arguments) any R-typed such reduct can apply to a. Its application has ordinary sort e, so its R assignment reduces to a literal sort by [C028](../research/claims/C028.md#1-what-a-body-typing-gives).

**Ruling out early stops.** For 2 ⇒ 1 inspect a typed reduct under the lambda of F(s). Before substituting for v the inserted expression v (v s e) B(s) stays neutral. If a copy survives, inversion down to its final argument types a reduct of B(s). Invert the arrow and remove unused declarations. If none survives, the body is a reduct of B(s) too, since the same erasures work with s in place of the inserted expression. These two possibilities follow step by step since a copy cannot become a lambda. Removal of later declarations uses [thinning](../formal/FrontierResearch/Thin.lean) since s:Y already gives a valid context.

For 3 ⇒ 1 a retained root application gives 2. After a root step every result is below B(z) by substitution, where

    z = a (a s e) B(s) ↠ s.

If a reduct of z has an R assignment in any extension of s:Y, that assignment must be **Y**. Invert the two projections, including intermediate λr:e bodies and reduced arguments. Y is normal, and each projection ignores its last argument. No reduct can become a lambda by confluence with s.

Mark whole copies of z. A reduction of B(z) carries each surviving mark on a reduct of z. A step inside a mark becomes equality when each mark is replaced by s. Every other step projects to a step because a mark cannot supply a lambda. Thus erasing marks gives a reduct of B(s).

This erasure preserves an R sorting. More precisely, allow disjoint marks in the subject and in declarations after s. Infer an assignment with some such marks erased on the old assignment. At a whole mark use s:Y exactly. Otherwise induct on the R proof. Lookup transports its declaration. At application both changed assignments reduce from the old ones, so join the two versions of the domain and keep the changed codomain. The instantiated result erases exactly the propagated marks. At introduction first transfer the product with the changed domain, then the body and then the same smaller product proof with the body's returned marks as well. At an assignment reduction carry marks along that path as above. Formation keeps literal sorts. This works because the marks use only s, fixed before all the other binders. Invert the erased arrow to finish 1.

**Closed argument.** The entire test also works with s replaced throughout the construction by i = λu:J.u, dropping s:Y. In 2 ⇒ 1 the outer v still blocks the inserted expression. In 3 ⇒ 1 the only lambda reduct of z is now exactly i, whose only R assignment is Y. Thus any step applying a marked lambda already applies i and is copied unchanged after erasure. No mark has free variables in this version.

By [C106's simultaneous loss](../formal/FrontierResearch/FixedPredicateOnce.lean#L29-L44), failure of the corresponding EP supplies one b failing 1 for both choices of s. Conversely failure of 5 is an ordinary counterexample. Thus the bound of two applications from the call onwards is sharp conditional on failure. In particular the argument F(s) must itself lack **every** R-typed reduct.

**Hide the call.** Put K(g) = Πk:(T→e). k M and declare p:Πg:H(j).K(g) after s, before g. Now λd:e.p g has R type e→K(g) under g:H(j). Under g:H(a) any R typing would sort a reduct of K(g) by [C055](../research/claims/C055.md) or direct inversion. The rigid k forces a typed reduct of M after dropping unused declarations. Thus even a normal five-node subject with g only as data can fail if EP fails. With i this takes just p and g, with one selected contraction changing the second declaration. Checking only the written path to g would miss the call inside K.

## Why normal written annotations are insufficient

Even requiring **one empty-stack call and normal written annotations and normal pop arguments on that path**, two later pops suffice to test EP. Zero or one cannot fail by the invariant. Keep the open s:Y version and put

    L = ΠT:e.T→T             I = λT:e.λt:T.t
    A(v) = J → ΠT:e.Πf:(T→e).Πt:T. f (v T t)          for v:L
    Q(v,y) = Πr:J. Πk:((e→b(v D s))→e).
                k (λd:e. y r D (λt:D.e→b(t)) s e)     for y:A(v)
    F′(v,y) = λu:X.B(u (u s e) Q(v,y))
    M′ = λd:e. (λv:L.λy:A(v).g F′(v,y)) I s .

The three annotations on g's path are normal. So are I and s. The first pop changes A(v) to A(I), with exactly the two successive contractions to D and Y. Lookup of s gives only Y.

The call headed by y in Q(v,y) has assignment b(v D s) by reducing its intermediate assignment to the product e→b(v D s). The term v D s has exact type D by reducing just the input domain. Thus Q(v,y):e and F′(v,y):P. As before, under H(j) the body assignment F′(I,s) j reaches B(j s e) by erasing the last input of the outer projection. This gives M′:T by R, hence the same ordinary judgment under H(a).

If 1 fails, no reduct of Q(I,s) has any R type. Invert the products and the rigid k call. The lambda would sort an assignment of a reduct of s r D (λt:D.e→b(t)) s e. All such assignments reduce from b(s) by lookup and [first-product projection](../research/claims/C038.md). Drop unused binders. Now repeat 2 ⇒ 1 with Q(I,s) as the last argument of u. A surviving copy is impossible and erasure still yields a reduct of B(s). Repeat 3 ⇒ 1 with that same last argument. Thus F′(I,s) a has no sorted reduct. Every assignment of the body of M′ under H(a) reduces from it by inverting the two introductions and applications. Neither ending is possible. This is conditional on the original loss, which remains open.

## Falsification and limits

Run `python3.12 -B experiments/route-a-closure/calls.py` with Python 3.12.5. All runs are deterministic. Independent substitution checks each directed projection. The [literal checker](../experiments/route-a-closure/audit.py) agrees on 124 assignments across eight finite queries, including the hidden call. With b(y) = Πm:J.y m e (λv:e.v) e, M under H(a) needs the last expansion at T. On 16 intermediate projection states, six untypable, the erasure check tried 104,448 insertions including 360 with R assignments. It uses all terms through seven nodes over e with s free, plus three controls. The closed check also applies each of 16 projection states to a fresh variable at J.

Across all 1,024 two-sort tables with 0:0 and 000, the [nine inputs](../experiments/route-a-closure/dependency.py) gave 9,216 positive pairs for each choice of s, including 3,072 with [C018](../research/claims/C018.md) streams. Blind comparison on the three stream shapes ran into the bounds on both sides in an initial run without the extra B arrow. The replay joins by reducing the small projections, leaving the stream alone. It also checks both bodies of M′ and the two directed introduction products on all 9,216 inputs. An initial attempt to infer the unreduced product instead missed a stream. That exact intermediate assignment is unnecessary.

**Delay.** In [3193](route-a-forced.md#a-candidate-and-its-falsifier), V = 0→L for L = 0 or the C018 stream for X ↦ X→X. Use U = (λx:0.x)ⁿ V and N:1,z:U,k:(N→V)→0. Take L₀(w) = k (λd:N.w), G = L₀((λv:V.v) z), f = λv:V.0→L₀(v) and

    b(y) = Πm:J. Πl:((0→G)→0). l (λd:0. y m V f z 0).

Under y:D the inner call returns G. Under s:Y it returns L₀(z), which is normal. Introducing d:N around z requires a reduct of U at 1. Each remaining identity forces sort 0 only, so all n must contract. V has both sorts. A three-choice cap at lambdas missed b(s), F(s) and the changed M at n = 4,8,16 for both tails. It succeeded at 0,1,2. Using n+2 choices found all twelve. Caps are 5 choices on the table run, 20,000 or 60,000 generator queries, 96 head steps, 24,000 nodes and 5,000 literal reducts. A cutoff gives no exclusion.

**Open.** Can the substitution into a supplied predicate destroy every R typing of every reduct, while its application to j still recovers a sort? Test the predicate on its own first. A positive answer there discards the candidate even if comparison on the whole application diverges.
