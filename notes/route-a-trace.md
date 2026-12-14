# What finite head computations can miss

14 December 2026 · [Route A #136](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Trace checks](../experiments/route-a-closure/trace.py) · [Rules](../research/problem.md)

**Result, informal.** Even a positive [C107](../research/claims/C107.md) input can have a return L such that **no finite application tree of weakly normalizing terms** weak-head reduces to e → L′ for any L →* L′. Normal forms here include annotations. This includes different operators at each stage. The [closed-call test](#a-closed-test-with-no-literal-identities) below also removes literal identities from potential failures without assuming Six. The obstruction can occur in the part that matters for a negative answer. If universal EP fails while [Six](../research/claims/C103.md) holds in Ω⁺, a failing C107 input in Ω⁺ has this same property. No existence of a failure is asserted.

## First try to break the argument

The [earlier test](route-a-closure.md#opening-the-recursive-tail-in-the-c107-test) could leave a recursive tail open when the same operator recurred. This fails for changing operators. One stage can simply return X. Its successor returns e → X. The head product is visible only after filling the first X. The script checks this with a typed loop as the tail.

Call a term independent here if, at each redex (λx:A.b) a, the function λx:A.b mentions none of the binders enclosing the redex. Use capture-free substitution throughout.

* Normal terms are independent. Application preserves independence at the root. Substituting an independent term for a free variable preserves independence. A new redex at an application boundary has the substituted lambda as function. It cannot mention an enclosing binder. Old redex functions cannot acquire such a dependency either. Hence weak-head steps preserve independence, since none enters a binder.
* The restriction matters. Inside Πw:e.(λz:e→e.z e) (λ_:e.w), the one contraction produces a function mentioning w at a redex. Both products are typable in ★.
* Suppose a finite application tree with weakly normalizing leaves reaches e → K by weak-head steps. Normalize just the leaves. By confluence the resulting independent tree still has a product reduct. Weak-head standardization gives a first product. By [head factorization](../research/claims/C038.md), this product is below e → K, so it is e → K₀ with K →* K₀. In particular K₀ is independent. All this is raw syntax and uses no R subject reduction.

## Mark a whole judgment

Use a fresh sort ξ with sole axiom ξ:ξ and rules (ξ,s,s) for each old sort s. Give the input pair (ξ,s) no other output. Keep old axiom and rule outputs unchanged on old inputs. Work under fresh w:ξ,t:w. Variables and old sorts translate unchanged. Insert a fresh unused binder d in each pair.

    E(Πx:A.B) = Πx:E(A).Πd:w.E(B)
    E(λx:A.b) = λx:E(A).λd:w.E(b)
    E(f a)    = E(f) E(a) t

Mark all old declarations too. E commutes with substitution on old variables. One original contraction takes two marked steps. R typing lifts by induction, with the extra product formation using (ξ,s,s). In particular the applied argument t has exactly the right type.

**Check every intermediate term.** The grammar below excludes w,t,d as standalone M variables. Here x ranges over source variables. A dummy d never occurs in its body.

    M ::= x | old sort | Πx:M.Πd:w.M | λx:M.λd:w.M | Q t
    Q ::= M M | λd:w.M

Erase paired binders to single binders, Q t to the erasure of Q, and λd:w.M to the erasure of M. Reduction preserves both classes and erases to a step or equality. Inside M M a principal contraction leaves λd:w.M. Applying this to t removes the pause. These are all root cases. Thus a normal reduct of E(C) would erase to a normal reduct of C. Every lambda in M either binds the dummy or immediately contains its binder. In either case it mentions w.

**R reflection.** Work first with a lookup presentation. Allow axioms and the declared type of each variable in the current context, with no separate start or weakening rule. Keep both abstraction premises, formation, application and assigned-type reduction. Every R proof gives a lookup proof by pushing weakening to leaves. Conversely in an R-valid context recover the leaves by start and weakening. At a product check its domain first. At a lambda check the product premise first and invert that sorting to validate the body context. These inductions do not require validity in arbitrary intermediate lookup contexts.

Take contexts consisting of w:ξ,t:w followed by M declarations and unused dummy declarations d:w in any order that respects scope. Erase the M declarations pointwise and drop the two markers and all dummies. All old variables must refer to M declarations. Work with fresh names. Erasure commutes with weakening, renaming and substitution of M for an old variable by induction on the grammar.

Induct on a lookup proof with the following three conclusions, applied at the indicated parse of the subject.

1. M has an M assignment. The erased subject has the erased assignment in the erased lookup context.
2. Q has assignment Πd:w.N for an M term N. Its erasure has the erased N as assignment.
3. Πd:w.N for an M term N receives only an old literal sort s. The erased N has that sort.

For lookup and old axioms use the context and signature restrictions. For the dummy product, w can receive only ξ, and the induction on the body gives an old sort. The only permitted output is that same sort. For a paired product, use 1 on the domain and 3 on the codomain. Both input sorts are old, so the original rule is available. For the inner lambda, 1 on its body drops the dummy and gives the claimed codomain. For the outer lambda, 2 on its body makes its product premise a paired M product. Apply 1 to that premise and introduce the erased lambda.

For M M the function premise assigns a literal product. By 1 the only M parse of a product has paired binders. The actual has exactly the first domain, so substituting in the inner codomain gives 2 and ordinary R application after erasure. For Q t use 2. Substitution for its unused dummy changes nothing. At an assignment reduction use closure of M, persistence of Πd:w.N with reductions only inside N, or irreducibility of a sort, respectively. The erasures require only reflexivity or assigned-type reduction.

Return to R when the erased context is valid, as it is for every application below. This proof allows any number of axiom or rule outputs at old inputs. It does not require R subject reduction.

Consequently if C has **no** R-sorted reduct at an old declaration, E(C) has none under its marked declaration. This is stronger than checking the initial encoding. Reusing e as ξ would be wrong in general. With 0:0, 1:1 and rules (0,0,0), (1,0,0), (0,1,0), the unsorted Πx:1.1 would gain sort 0.

## A C107 input carrying the obstruction

Use [C106](../research/claims/C106.md)'s J′ and J, distinct from C107's declaration notation.

    J′ = ΠX:e.ΠF:X→e.Πv:X. F ((λu:X.u) v)
    J  = ΠX:e.ΠF:X→e.Πv:X. F v
    D  = J → J′       Y = J → J       i = λs:J.s

Take any x:D ⊢R C:e. Under w,t write A = E(D), V = E(Y), U = E(C) with x free. Then A →* V. Define the following with fresh names, with y:V in M.

    F = λx:A.e → U                 M = U[((λv:A.v) y)/x]
    b(h) = Πw:ξ.Πt:w.Πs:J.Πy:V.Πk:((e → M) → e).
             k (λd:e.h s A F y e)
    p = λz:B.z D (λh:D.e → b(h)) i

Only A,V,U are marked in this construction. The old B,r′,r,J,J′,D,i keep their R typings by weakening and signature inclusion. Here B,r′,r are the fixed [C107 operators and type](../research/claims/C107.md). In h:D the call h s has type J′. Its continuation through y has assignment F ((λv:A.v) y), reducible to e → M. The identity at A accepts y by reducing only its assigned domain to V. Its result has the exact type A, so M:e by R substitution. Thus b(h):e and p:B → e in R, the latter by reducing the last domain D to Y. The two paths are

    p r′ →wh* e → b((λv:D.v) i)       p r →wh* e → b(i).

The old codomain has R sort e by exact substitution. Set L = b(i). In **every** reduct of L the operator i s remains that call or becomes s, a bound variable. The arguments A,F,y,e cannot disappear. In particular F retains a reduct of U. If C has no normal form, each such reduct of U contains a redex whose function mentions the very first binder w. Hence no reduct of L is independent.

**Why this covers genuine losses if they exist.** Failure of universal EP gives by C106 an input C as above with no R-sorted reduct in x:Y. Reflection transfers the loss to U in w,t,x:V. If some reduct of L were R-sorted, invert its products. Return to the original declarations in order by exact R substitution. Each original variable has the reduced declaration as an assignment by type reduction, and each original prefix is R-valid. No general change of declarations in R is assumed. The rigid k application forces a typing of the lambda argument. Invert it and substitute e for d to obtain an R-sorted assignment of a reduct of i s A F y e. As in [C106's tracking argument](../research/claims/C106.md#why-allowing-any-typed-reduct-does-not-help), i s and s have assignments below J. The successive assignments are below its successive codomains at A,F,y, hence below F y. The first product of F y is e → U[y/x]. Product factorization at the last application places the sorted assignment below U[y/x]. Drop the unused k and s as in [C044](../research/claims/C044.md). This contradicts the transferred loss. Conversely p r:e and ordinary subject reduction give e → L:e in D. EP at this literal sort would force the same R judgment. Product inversion and substitution of e for its dummy would then sort L.

For Ω⁺ take the finite sorts and clauses used in the original proofs and put their non-e part plus ξ in a single new [Ω table](../research/claims/C024.md). Use the outer e and its mixed rules. In particular (ξ,e,e) is automatic. No new assignment at old symbols is introduced by this copy, since old inputs have only copied outputs or the original mixed rules. Reflection first erases the marks, then reads the copied labels back. In ★ alone one can instead mark using w:e with the unique rule. Under Six in the original system C cannot normalize. Otherwise ordinary context conversion to x:Y and subject reduction give its normal form sort e there. Y is normal, so C103(4) gives this R sorting, a contradiction.

## A closed test with no literal identities

**Universal EP fails if and only if there is a closed R-sorted call with a single head contraction to a product having no R-sorted reduct, where neither the call nor any of its compatible reducts contains a literal λv:T.v.** One may require the argument to be a constant function of the form λs:G.λd:ξ.s. Use the finite table copy above in Ω⁺. The equivalence also holds separately in ★. No Six hypothesis is needed.

* Use C106's other conclusion for the same C. It can be a literal product with C[i/x] lost in the empty context. Now use ξ itself for both w and t. Denote this spelling of E by E₀. The reflection proof still applies with no marker declarations. A literal ξ in dummy position has only sort ξ, and ξ is excluded from old sorts. In ★ use e in those positions. There is only one sort, and the induction is on the chosen parse, so no disjointness of labels is required.
* Put G = E₀(J), A₀ = E₀(D), V₀ = E₀(Y), a = E₀(i) and U₀ = E₀(C). Then a = λs:G.λd:ξ.s has type V₀. In (λx:A₀.U₀) a reduce only the assigned domain A₀ →* V₀. This gives R sort e. One head contraction yields E₀(C[i/x]) by substitution. Reflection on every reduct excludes every R sorting.
* Before that contraction the outside lambda has a product body which remains a product. Its components and argument stay in the marked grammar. After contraction the entire result stays there. Each paired lambda has a lambda body and each dummy lambda ignores its argument. Thus no literal identity can occur, even inside annotations. Conversely EP at the ordinary sort of the contractum would give that very R sort, by ordinary subject reduction and irreducibility of a literal sort.
* This limits the [Route B source test](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/71653b325f3f81c65f7108fdc525d295fea242d6/notes/2026-12-14-head-provenance.md). Every Project path from any one reduct of this source uses only the direct moves of [C040](../research/claims/C040.md). Each subsequent head step inside a selected annotation lifts to a compatible step of the whole term, so a wrapper cannot appear. C040 applies by ordinary subject reduction. Hence absence of an infinite Project path on this very source is insufficient as a shortcut unless EP is proved. This says nothing about a different source or a path following assigned types.

## Consequence for the search

Take C without a normal form. Suppose an **open** application tree with weakly normalizing leaves weak-head reduces to e → K before its parameters are filled, and L →* Kσ for some capture-free σ. Normalize the leaves as above. Then L →* K₀σ. If K₀ is already a product, no redex function inside it can acquire the outer w from σ. Any redex inside an inserted argument also ignores that w. This contradicts the retained U. Only a variable K₀ = X can become this product. For example Πw:ξ.X becomes Πw:ξ.↑σ(X), where ↑ lifts past w. Dependence on a binder internal to σ(X) would not suffice. Thus σ(X) must supply an entire reduct of L. In a valid R telescope with an exact R substitution and an ordinary sorting of K, this is circular. Ordinary reduction sorts X, so its declaration reduces to a sort by variable generation and confluence. Assignment reduction at σ(X) already gives the sought R sorting on that exact directed path. This does not transport R typing forward along a subject reduction.

Run `python3.12 -B experiments/route-a-closure/trace.py`. Python 3.12.5 checked 355 finite residuals, 2,191 assignment sets against a literal checker, 360 head steps, and 106,496 comparisons of assignment sets before marking and after erasure (26 terms across all 4,096 labelled two-sort tables). The positive example uses C = Πg:(D → e). g x → T₀ with the [C018](../research/claims/C018.md) loop. A normal form of T₀ would contain a strictly smaller normal form for T₁ inside its exposed frame, and so on forever. Thus C has no normal form. Both returns are nevertheless sorted. All 33 immediate reductions of L retained dependence. The closed call and contractum were R-sorted both in ★ and with a fresh sort. In each system the 30 combined one-step outcomes had no literal identity. All 12 reducts of the smaller call with C = Πg:(D → e).g x also passed. The unfolded marked seed exceeded the 20,000-query limit and passed with 60,000. An earlier script included the unnecessary (ξ,ξ,ξ) rule. The counts above were reproduced after removing it. These are bounded implementation checks.

**EP remains open.** The test rules out a particular strategy based on assembling normal pieces. It does not rule out proofs that work under binders. A useful next test must allow redex functions to depend on the surrounding variable without assuming their result is already sorted.
