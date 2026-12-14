# What finite head computations can miss

14 December 2026 · [Route A #136](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Trace checks](../experiments/route-a-closure/trace.py) · [Rules](../research/problem.md)

**Result, informal.** Even a positive [C107](../research/claims/C107.md) input can have a return L such that **no finite application tree of weakly normalizing terms** weak-head reduces to e → L′ for any L →* L′. Normal forms here include annotations. This includes different operators at each stage. The obstruction can occur in the part that matters for a negative answer. If universal EP fails while [Six](../research/claims/C103.md) holds in Ω⁺, a failing C107 input in Ω⁺ has this same property. No existence of a failure is asserted.

## First try to break the argument

The [earlier test](route-a-closure.md#opening-the-recursive-tail-in-the-c107-test) could leave a recursive tail open when the same operator recurred. This fails for changing operators. One stage can simply return X. Its successor returns e → X. The head product is visible only after filling the first X. The script checks this with a typed loop as the tail.

Call a term independent here if, at each redex (λx:A.b) a, the function λx:A.b mentions none of the binders enclosing the redex. Use capture-free substitution throughout.

* Normal terms are independent. Application preserves independence at the root. Substituting an independent term for a free variable preserves independence. A new redex at an application boundary has the substituted lambda as function. It cannot mention an enclosing binder. Old redex functions cannot acquire such a dependency either. Hence weak-head steps preserve independence, since none enters a binder.
* The restriction matters. Inside Πw:e.(λz:e→e.z e) (λ_:e.w), the one contraction produces a function mentioning w at a redex. Both products are typable in ★.
* Suppose a finite application tree with weakly normalizing leaves reaches e → K by weak-head steps. Normalize just the leaves. By confluence the resulting independent tree still has a product reduct. Weak-head standardization gives a first product. By [head factorization](../research/claims/C038.md), this product is below e → K, so it is e → K₀ with K →* K₀. In particular K₀ is independent. All this is raw syntax and uses no R subject reduction.

## Mark a whole judgment

Use a fresh sort ξ with ξ:ξ and (ξ,s,s) for each old sort s. Give the input pair (ξ,s) no other output. Keep old axiom and rule outputs unchanged on old inputs. Work under fresh w:ξ,t:w. Variables and old sorts translate unchanged. Insert a fresh unused binder d in each pair.

    E(Πx:A.B) = Πx:E(A).Πd:w.E(B)
    E(λx:A.b) = λx:E(A).λd:w.E(b)
    E(f a)    = E(f) E(a) t

Mark all old declarations too. E commutes with substitution on old variables. One original contraction takes two marked steps. R typing lifts by induction, with the extra product formation using (ξ,s,s). In particular the applied argument t has exactly the right type.

**Check every intermediate term.** The grammar below excludes w,t,d as standalone M variables. Here x ranges over source variables. A dummy d never occurs in its body.

    M ::= x | old sort | Πx:M.Πd:w.M | λx:M.λd:w.M | Q t
    Q ::= M M | λd:w.M

Erase paired binders to single binders, Q t to the erasure of Q, and λd:w.M to the erasure of M. Reduction preserves both classes and erases to a step or equality. Inside M M a principal contraction leaves λd:w.M. Applying this to t removes the pause. These are all root cases. Thus a normal reduct of E(C) would erase to a normal reduct of C. Every lambda in M either binds the dummy or immediately contains its binder. In either case it mentions w.

**R reflection.** For the induction use syntax-directed lookup in a given context, keeping both premises of abstraction and the assigned-type reduction rule. This presentation follows from the displayed R rules by carrying weakenings to leaves. Conversely it gives R proofs in valid contexts. At a lambda use the product sorting first to recover a valid body context. In an encoded context of M declarations interleaved with unused d:w, erase the declarations and discard w,t and the d's. Simultaneously induct on the typing proof.

* An M subject receives an M assignment and both erase to a source typing. A Q subject receives Πd:w.N with N in M and erases to a typing at the erasure of N. A product Πd:w.N with N in M can receive only an old literal sort s and its erased body has that sort.
* Lookup and old axioms preserve the first assertion. For the dummy product, w has only ξ, and (ξ,s,s) returns precisely the body sort. For an ordinary paired product both input sorts are therefore the original ones. For the inner lambda drop d from the erased context. At the outer lambda, the Q result makes the product premise an M product, so that premise gives its erased formation.
* In M M the function assignment must be a paired product. Substitute in its inner codomain to obtain the Q conclusion. In Q t the dummy disappears. Trailing assignment reductions use the grammar closure just proved. This rules out extra assignments even when old axiom pairs or rule outputs are multivalued.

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

Here B,r′,r are the fixed [C107 operators and type](../research/claims/C107.md). In h:D the call h s has type J′. Its continuation through y has assignment F ((λv:A.v) y), reducible to e → M. The identity at A accepts y by reducing only its assigned domain to V. Its result has the exact type A, so M:e by R substitution. Thus b(h):e and p:B → e in R, the latter by reducing the last domain D to Y. The two paths are

    p r′ →wh* e → b((λv:D.v) i)       p r →wh* e → b(i).

The old codomain has R sort e by exact substitution. Set L = b(i). In **every** reduct of L the operator i s remains that call or becomes s, a bound variable. The arguments A,F,y,e cannot disappear. In particular F retains a reduct of U. If C has no normal form, each such reduct of U contains a redex whose function mentions the very first binder w. Hence no reduct of L is independent.

**Why this covers genuine losses if they exist.** Failure of universal EP gives by C106 an input C as above with no R-sorted reduct in x:Y. Reflection transfers the loss to U in w,t,x:V. If some reduct of L were R-sorted, reopen its binders at the original declarations. The old variables can take the reduced declarations by assignment reduction. The rigid k application forces a typing of the lambda argument. Invert it and substitute e for d to obtain an R-sorted assignment of a reduct of i s A F y e. As in [C106's tracking argument](../research/claims/C106.md#why-allowing-any-typed-reduct-does-not-help), i s and s have assignments below J. The successive assignments are below its successive codomains at A,F,y, hence below F y. The first product of F y is e → U[y/x]. Product factorization at the last application places the sorted assignment below U[y/x]. Drop the unused k and s as in [C044](../research/claims/C044.md). This contradicts the transferred loss. Conversely p r:e and ordinary subject reduction give e → L:e in D. EP at this literal sort would force the same R judgment. Product inversion and substitution of e for its dummy would then sort L.

For Ω⁺ take the finite sorts and clauses used in the original proofs and put their non-e part plus ξ in a single new [Ω table](../research/claims/C024.md). Use the outer e and its mixed rules. In particular (ξ,e,e) is automatic. No new assignment at old symbols is introduced by this copy, since old inputs have only copied outputs or the original mixed rules. Reflection first erases the marks, then reads the copied labels back. In ★ alone one can instead mark using w:e with the unique rule. Under Six in the original system C cannot normalize. Otherwise ordinary context conversion to x:Y and subject reduction give its normal form sort e there. Y is normal, so C103(4) gives this R sorting, a contradiction.

## Consequence for the search

Take C without a normal form. Suppose an **open** application tree with weakly normalizing leaves weak-head reduces to e → K before its parameters are filled, and L →* Kσ for some capture-free σ. Normalize the leaves as above. Then L →* K₀σ. If K₀ is already a product, no redex function inside it can acquire the outer w from σ. Any redex inside an inserted argument also ignores that w. This contradicts the retained U. Only a variable K₀ = X can become this product. For example Πw:ξ.X becomes Πw:ξ.↑σ(X), where ↑ lifts past w. Dependence on a binder internal to σ(X) would not suffice. Thus σ(X) must supply an entire reduct of L. In a valid R telescope with an exact R substitution and an ordinary sorting of K, this is circular. Ordinary reduction sorts X, so its declaration reduces to a sort by variable generation and confluence. Assignment reduction at σ(X) already gives the sought R sorting on that exact directed path. This does not transport R typing forward along a subject reduction.

Run `python3.12 -B experiments/route-a-closure/trace.py`. Python 3.12.5 checked 355 finite residuals, 2,191 assignment sets against a literal checker, 360 head steps, and 106,496 comparisons of assignment sets before marking and after erasure (26 terms across all 4,096 labelled two-sort tables). The positive example uses C = Πg:(D → e). g x → T₀ with the [C018](../research/claims/C018.md) loop. A normal form of T₀ would contain a strictly smaller normal form for T₁ inside its exposed frame, and so on forever. Thus C has no normal form. Both returns are nevertheless sorted. All 33 immediate reductions of L retained dependence. The unfolded marked seed exceeded the 20,000-query limit and passed with 60,000. This is a bounded implementation check.

**EP remains open.** The test rules out a particular strategy based on assembling normal pieces. It does not rule out proofs that work under binders. A useful next test must allow redex functions to depend on the surrounding variable without assuming their result is already sorted.
