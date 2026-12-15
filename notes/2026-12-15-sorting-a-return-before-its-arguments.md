# Sorting a return before supplying its arguments

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7753493343) · [Historical problem](../research/problem.md)

**Historical EP is open.** Three compatible contractions in a call on the polymorphic identity suffice to test EP. Two always preserve the sort. There is also a fixed [two-parameter test](#fourth-test-a-single-lambda-with-a-variable-for-its-body) with one lambda in the whole source. Its body is a bare variable. The disputed declaration can be normalized in five contractions, and four suffice for unconditional transport. These are ordinary proofs. The counts concern the displayed terms, with no bound on the ambient types or hidden assignments.

## Plan

In [(6) of the head calculation](2026-12-15-which-head-steps-need-an-open-domain.md#attain-seven-without-leaving-a-final-redex) test the open assignment before supplying the arguments. Try to justify the applications ending at introductions, including lambdas inside a return. Compare [C097](../research/claims/C097.md), [C105](../research/claims/C105.md), [C111](../research/claims/C111.md), [exact normal inputs](2026-12-15-after-the-projected-function-is-applied.md#third-test-all-choices-of-a-sorted-return), the [two branches](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation) and [paired binders](2026-12-14-head-test-limit.md). Pivot within eight unsuccessful tests.

## First test. Termination of a particular assignment check

Excluding every lambda whose immediate body has a variable head other than its own binder suffices for existence of a compatible R typing by the [block theorem](2026-12-15-restoring-sort-names-along-products.md#sixth-test-a-condition-on-the-head-alone) and [realization under supplies](2026-12-15-supplying-an-argument-last.md#first-test-a-loose-proof-accepts-more-images-than-it-can-type-again). There is an additional conclusion in ★, with sole sort e. On the entire class of that block theorem the [recursive principal check](2026-12-15-sorting-the-principal-assignment.md#first-test-which-assignments-would-suffice) terminates. That check can diverge on other R-typed terms.

Use ordinary typing D and assignment reduction alone in R. For each maximal consecutive block

    λx₁:A₁. … λxₙ:Aₙ.b        n ≥ 1

require that the leftmost head of b, if a variable, be one of these xᵢ. Inspect every field. Compute the principal assignment P of a variable by lookup, of a product or sort as e and of an abstraction as the product of its annotation and the principal assignment of its body. At application expose the first product of the function's principal assignment by weak-head steps and return its codomain at the unchanged argument. Do not simplify that result. The check visits every immediate subterm and, at **each** lambda, also the principal assignment of its body in the corresponding scope.

Use finite records in the manner of [C040](../research/claims/C040.md). Variables and sorts need nothing. Products and applications record both children. A block records all its domains, its terminal b and one extra child at P(b), with the indicated restriction on the head. This calculation makes sense **on raw syntax** as a partial operation. A variable head looks up its block domain weakened to that site. A literal lambda head uses the iterated product of its own domains ending in its own terminal calculation. Sort and product heads give e. Consume the actual arguments in order as above. Require success.

* Simultaneous substitution by recorded expressions preserves records. First prove weakening, then induct on records under lifted substitutions. The terminal variable is fixed by the block. The other allowed heads keep their constructors. A whole terminal b cannot turn into another lambda. The terminal calculation commutes with substitution, by descent into the literal head blocks and because every step to an exposed product persists, including when the written arguments change. Thus the extra child is supplied by induction too. No such commutation is asserted at an arbitrary free variable.
* A head path to a product preserves records. At a block head one must consume the **entire** block or be left at a lambda. Substitute those recorded arguments in its recorded body, reattach the remaining arguments and continue by induction on the remaining length. No retention at a partially applied block is needed.
* Construct records by induction on the checked syntax of an ordinary judgment. All written parts have ordinary typings by generation. For the extra child begin with the record of the appropriate weakened domain, e, or the product assembled from the smaller head block's domains and terminal assignment. Ordinary generation, uniqueness in ★, confluence and head standardization justify every requested product as in the principal calculation. Each time use the preceding bullet, take the codomain record and substitute the argument with its record. The last record is the extra child.
* Read back finite checks by induction on records. At a block we have checks of its domains, b and P(b). For each intermediate suffix the required principal expression is a product built from a suffix of those domains and P(b). Combine their checks using the product clause. Use these checks from the innermost binder outward.

Thus in an R-valid context even the exact P is assignable. This does not prove termination for unguarded blocks. Nor is exact P the appropriate generalization to a nonfunctional table. For example take axioms 0:0, 0:1, 2:3 and rules (0,0,0), (3,0,2), (2,1,2). In d:2 put Y = (λz:0.0) 0 and A = Πw:2.Y. One can introduce λx:A.x d at Πx:A.0 by reducing Y. But Y has only sort 0 and A only sort 2, so the product ending in the computed Y does not form. This independent review control concerns exactness only.

## Second test. Three compatible steps

Use Ω⁺ with the new e for historical EP in all specifications, or ★ for EP there. In either case take any lower bound on the length of the R-valid target Γ. Write

    H = ΠX:e.X → X          i = λX:e.λx:X.x          G = H → e .

**Theorem.** For normal v with Γ ⊢R v:G every compatible reduction of v i of length at most two retains R sort e. Requiring even *some R typing* of each normal endpoint after three steps is equivalent to the corresponding EP. One can require the whole graph to be a path of length three.

The first contraction, if present, uses the closed normal H. Indeed the annotation is forced by normality and inversion. The only new redexes are calls of the substituted i at its first argument, with annotation e. Both steps therefore preserve e by [C111](../research/claims/C111.md#how-to-recover-the-arguments), including under any binders.

Here are the exact inputs from [the earlier construction](2026-12-15-which-head-steps-need-an-open-domain.md#third-test-arrange-the-refusal-in-a-fixed-normal-domain). Use a normal telescope Z, normal E of R sort e there and any normal supply σ with R assignments convertible to the specialized declarations in Γ. Write Q = Eσ. Use its J₀, J(p), A(p), j and [B(p,y)](2026-12-15-which-head-steps-need-an-open-domain.md#fourth-test-keep-p-free-in-the-checking-application). We recall the properties used here.

1. In p:H the type A(p) = J₀ → J(p) is normal of R sort e. At i there is exactly one two-step path to D₀ = J₀ → J₀. Inside the second argument of t in J this changes i X w to (λx:X.x) w to w. The X and w are locally bound. The closed j = λs:J₀.s has R type D₀.
2. In p:H,y:A(p) the normal B(p,y) has R sort e. Its only free use of p is as a whole argument, and y occurs just once, in y s t e. Thus B(i,y) is normal with y still a variable.
3. An R typing at any reduct of B(i,j) implies some R-sorted reduct of Q by (4) there. The assignment after y s t e is the point at which this argument reads the supplied spine.

Take

    m(p) = Πy:A(p).B(p,y)             v = λp:H.m(p)
    N₀   = Πy:D₀.B(i,y) .

These give v:G by R and the entire reduction v i → m(i) → Πy:A₁.B(i,y) → N₀, with A₁ the intermediate annotation in item 1. Any R typing of N₀ gives an R sorting of B(i,y) under y:D₀. Substitute j **exactly**. Item 3 applies. No reduction of j s in the subject was needed to extract the loss. Conversely EP gives the exact R sort e to N₀ by ordinary subject reduction. For sufficiency use [C089](../research/claims/C089.md#tests) with Seven for the chosen length bound. In a failure Q is already normal and has no R typing in Γ. The older closed prefix and the entire unchanged local suffix occur in the construction of B. No inference from a failure of just the closed test is used.

This is compatible with the [four safe weak-head steps](2026-12-15-which-head-steps-need-an-open-domain.md#first-test-keep-the-free-identity-parameter-until-after-the-fourth-step). Here the first step already reaches a product. The second and third take place inside its domain. Leaving y open moves the application to j into the inversion proof.

## Third test. Two uses of the same function

Here is a fixed lambda-free expression with just one free name.

    T = G → G              F:T
    U(F) = Πu:G.Πh:(G → e).h (F (F u)) .

All declarations have sort e. Take any normal f:T by R in Γ. Thus U(f) itself has R sort e by exact substitution. Allow redex contractions anywhere inside it. A c-step has unused parameter or normal annotation with free names only from Γ, as in [exact transport](2026-12-15-which-comparisons-can-force-a-head-display.md#first-test-exact-transport-of-the-subject).

**Up to four steps all contractions are c-steps.** If f is neutral nothing can happen. Otherwise f begins with λq:G by inversion and normality. Its body is either neutral or λp:H.b. It cannot be a product or sort at G. For a neutral body the inner f u reduces to a neutral expression with no new redex, since u is a variable. Even if the outer application first makes several copies, only contractions at G are possible. In particular a copy in function position still has a neutral head after contracting it.

For the double lambda there must be a contraction of the outer f to create any use of its q, and a contraction of an inner f u to supply a literal lambda. These two steps at G can occur in either order. Reduction in f u before it is supplied stops at λp:H.b[u/q]. The earliest additional contraction other than another copy of f u is therefore at step three. It applies that lambda to some t. Every original q spine has at most one argument, since the result e cannot be used as a function. At step four we may repeat earlier kinds of steps or have created a redex by inserting t at an applied occurrence of p. In the latter case the original argument at q t had ordinary type H. If a lambda, its normal annotation was e. It cannot have been q or headed by q, since neither G nor e converts to H. Hence even after the earlier substitution, a lambda at its root has annotation e. This proves the assertion. It handles contractions inside operands and annotations as well.

Consequently every normal form reached in at most four steps has R sort e by C111 with closed normal annotations. Moreover if there is **one** such path, U(f) has the comparison (1) of the exact transport result against **any** convertible assignment. Indeed that assignment reduces to the same normal form. Thus at a lookup demanding U(f), or e → U(f), the full R proof can be transported with this comparison, provided the other lookups pass too. This works at arbitrary later dependent applications. In particular, using only one occurrence as in h (F u) always permits the transport.

### Five steps

For the m of test two put

    f = λq:G.λp:H.(q i) → m(p) .

This is a normal R term of type T by formation. In U(f) the two contractions at G give

    Πu:G.Πh:(G → e).h (λp:H.(((λs:H.(u i) → m(s)) i) → m(p))) .

The variable u is fresh for m. Only the application at H can now contract. This leaves m(i) and hence exactly the two steps of test two. The normal form is

    N = Πu:G.Πh:(G → e).h (λp:H.((u i) → N₀) → m(p)) .

The first two contractions commute since q is used exactly once. Both are required, so **every maximal path has length five**. Inverting any R typing of N forces a sorting of N₀, by going through the argument of h, its lambda body and the product domains. Remove the unused names by [strengthening](../formal/FrontierResearch/Thin.lean). Thus asking for even one R typing of the normal form in this five-step test is equivalent to the corresponding EP, by test two. In the displayed witness q occurs just once. Of the two uses of p, only the one in A(p) is applied.

An attempted generalization from the first four steps to normalization of every U(f) failed. The result of p D a can itself be applied to further arguments, even if D is closed and normal. Replacing p by i can then put a in function position. There is no inference of general termination. The displayed five-step test needs no such trailing arguments.

## Fourth test. A single lambda with a variable for its body

Use the lambda-free T and U(F) of test three. For V write K(V) = (e → V) → e. Consider just the following normal source, including its two declarations.

    F:T, z:U(F)   ⊢   S = Πk:K(U(F)).k (λd:e.z)  : e .

This uses the common rules with **all** subjects, assignments and declarations normal and no assignment changes. In particular U(F) has sort e by the two applications of F, the application of h and product formation, and e → U(F) forms directly. Use any normal f:T by R as first image. As second image allow any normal term a having an R assignment convertible to U(f). Keep Γ R-valid and arbitrarily long as before.

**Question.** Must S[f,a] have some reduct with some R sort? This is equivalent to the corresponding historical EP even if U(f) is required to have the five-step graph just displayed. With any path to normal form of length at most four, the raw instance already has R sort e by test three.

Here is the converse construction, retaining the open y in the earlier proof. Use fresh names and put

    I = λx:D₀.x
    V(r,l) = Πu:G.Πh:(G → e).h
               (λp:H.((u i) → Πy:D₀.B(r,l y)) → m(p))
    Y = Πr:H.Πl:(D₀ → A(r)).V(r,l) .

The m(p) is unchanged. Under r:H, l:D₀ → A(r), y:D₀, the expression l y has exactly A(r), so B(r,l y) has R sort e by exact substitution in the open proof. Consequently V(r,l) has R sort e, including the indicated introduction at G. All expressions in Y are normal. In particular the only new operator l is a variable. Y has R sort e.

Append a fresh variable b:ΠX:e.X to Γ and weaken the earlier terms. Supply

    a = b Y i I .

This is normal. Its R assignment V(i,I) is available by application, reducing the assigned domain D₀ → A(i) to D₀ → D₀ at I alone. Conversely every assignment reduces from V(i,I) by [variable-spine inversion](../research/claims/C088.md#1-a-normal-call). This continues to hold under any further valid declarations. The unique redex in V(i,I) is I y inside B(i,I y). Its contraction gives **exactly N**. Thus V(i,I) is convertible to U(f) and every reduct of V(i,I) reaches N using only a closed normal annotation.

In any reduct of S[f,a] the variable k still has the indicated lambda as argument, with a unchanged. Inversion of introduction supplies an R sorting of an assignment of a. The preceding paragraph and C111 give an R sorting of N there. Strengthen away the unused declarations. Test three now gives the required sorted reduct of Q. Choosing a failed Seven would contradict this. Conversely EP sorts even the raw instance by ordinary substitution and EP at the irreducible sort. Neither the supply nor Γ is required to be closed.

**Alternative with sorted assignments at both images.** Replace z:U(F) by z:e → U(F) and the body z by z e. Put

    W = (λr:H.λl:(D₀ → A(r)). e → V(r,l)) i I .

W has R sort e by the same domain join, and its first product by head evaluation is e → V(i,I). Supply z by the new variable g:W. Now all assignments of g e reduce from V(i,I) by head factorization. Apply the same argument. Here both supplied images have R-sorted R assignments. The requested return U(f) itself has R sort e and is convertible to the actual return. It is the move between these two assignments that still needs a proof. In the bare-variable version requiring a sorted assignment in the prescribed class would suffice immediately.

The two-parameter count is minimal for the open sorted-reduct test by [C089](../research/claims/C089.md#a-required-call-inside-a-declaration). One lambda is also minimal. On lambda-free syntax one can transport by lookup, joining the domains at applications and using exact sorts at products as in [C097](../formal/FrontierResearch/VisibleArgumentBare.lean). These counts concern the source. The actuals can contain arbitrarily large syntax. They differ from the earlier [two lambda images](2026-12-15-after-the-projected-function-is-applied.md#fourth-test-one-fixed-normal-source-with-two-parameters), where the second image is also an abstraction. The polymorphic type H in the first lookup causes no problem by itself. [C105](../research/claims/C105.md) does not justify treating the applied F in the second declaration as a type variable leaf.

### Kernel check of the forced sorting

The following checked on Lean 4.33.1 using `lake env lean --stdin` in `formal/`. Two elaboration attempts applied the implicit arguments of Track too early. The final form passes them explicitly. The reported axioms are propext, Classical.choice and Quot.sound for force, and propext and Quot.sound for supply.

The first lemma takes any reduct of the lambda in the checker, with a normal annotation and a body whose reducts' assignments all reduce from v. One [permitted parallel step](../formal/FrontierResearch/DependentReadPass.lean) from v to a normal N suffices to recover an R sorting of N. In our use that step contracts I y. The second lemma supplies the assignment bound for the neutral image with **any** variable index, taking the last argument to be I. Weaken all terms to the lambda body scope. These lemmas do not formalize the construction of B, the counts or the equivalences.

```lean
import FrontierResearch.DependentReadPreserve
import FrontierResearch.FixedPredicateTrack
namespace FrontierResearch.HiddenReturn
open Tm Regular DependentRead FixedPredicate
open ExtraArgument.Fixed (NF)
open FreshApplied (Fresh)
open TwinStream (Head)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e : S}
  {m n v B N A T C Y i : Tm S} {k : Nat}

theorem force (w : Fresh P e) (x : Track P (A :: Γ) m v)
    (p : Pass P e v N) (nf : NF N) (na : NF A) (s : Red (lam A m) n)
    (h : R P Γ n T) : ∃ t, R P (A :: Γ) N (sort t) := by
  obtain ⟨_, _, rfl, r, u⟩ := Root.fromLam s
  cases na.frozen r
  obtain ⟨_, _, _, y, g⟩ := Repair.generation h
  obtain ⟨_, _, _, d, _⟩ := Pair.form g
  obtain ⟨_, l, t⟩ := p.project (x u y)
  cases nf.frozen t
  exact ⟨_, keepSort w d l⟩

theorem supply (l : Lookup Γ k (pi (sort e) (var 0)))
    (g : NF Y) (t : NF i) (r : Head Y (pi A B))
    (s : Head (B.inst i) (pi C v)) (j : Tm S) :
    Track P Γ (app (app (app (var k) Y) i) j) (v.inst j) := by
  have a : Track P Γ (app (var k) Y) Y :=
    Track.neutral (variableAt l) .nil (fun h => by cases NF.var.frozen h) Y
  have b : NF (app (var k) Y) := .app .var g (by intro _ _ h; cases h)
  have c : NF (app (app (var k) Y) i) := .app b t (by intro _ _ h; cases h)
  intro n U p d
  exact Track.neutral (a.neutral r (fun h => by cases b.frozen h) i) s
    (fun h => by cases c.frozen h) j p d
#print axioms force
#print axioms supply
end FrontierResearch.HiddenReturn
```

## Fifth test. Independent raw reduction count

Use [the C041 enumerator](../experiments/pair-witness/probe.py), SHA-256 `f77571f45c86d9bb90bf21471c447a4c48113193bd76b96c65955f40b26911b4`, in Python 3.12.4 at b868773. Run the block with `python3.12` from the repository root. Choose the empty telescope with E = e, so this is a positive control. The lambda terms in B are included. The three graphs for v i, U(f) and V(i,I) have respectively 4, 7, 2 vertices and 3, 7, 1 edges. The lists of maximal path lengths are [3], [5,5], [1]. The latter two have the same unique normal endpoint by direct syntax comparison. This computation checks reductions only.

```python
from runpy import run_path
r = run_path("experiments/pair-witness/probe.py")
e, step, closure = r["E"], r["steps"], r["closure"]
def a(f,*args):
    for x in args: f = ("@",f,x)
    return f
def P(x,d,b): return ("pi",x,d,b)
def L(x,d,b): return ("lam",x,d,b)
def arr(d,b): return P("_",d,b)
def raw(t,s=()):
    if isinstance(t,str): return ("v",s.index(t))
    if t == e: return t
    if t[0] == "@": return ("@",raw(t[1],s),raw(t[2],s))
    op,x,d,b = t
    return (op,raw(d,s),raw(b,(x,)+s))
H = P("X",e,arr("X","X"))
i = L("X",e,L("x","X","x"))
G = arr(H,e)
O = P("X",e,arr(arr("X",e),arr("X",e)))
def op(x): return L("X",e,L("F",arr("X",e),L("w","X",a("F",x))))
def J(x): return P("t",arr(O,arr(O,e)),a("t",op("w"),op(x)))
J0 = J("w")
D = arr(J0,J0)
A = arr(J0,J(a("p","X","w")))
def tag(f,v): return P("k",arr(arr(e,f),e),a("k",L("d",e,v)))
T = P("f",e,arr("f",e))
z = a("u",e)
t = L("z0",O,L("z1",O,a("z0",T,L("v",T,a("v",e,z)),
    L("f",e,L("w","f",a("z1","f",L("x","f",arr(e,tag("f","x"))),"w"))))))
K = P("q",H,P("f",e,P("w","f",arr(arr(e,tag("f",a("q","f","w"))),e))))
def B(p,y): return P("u",P("X",e,"X"),P("s",J0,P("l",K,
    a("l",p,e,z,L("d",e,a(y,"s",t,e))))))
m = P("y",A,B("p","y"))
v = L("p",H,m)
N0 = P("y",D,B(i,"y"))
f = L("q",G,L("p",H,arr(a("q",i),m)))
def wrap(c): return P("g",G,P("h",arr(G,e),a("h",c)))
def V(c): return wrap(L("p",H,arr(arr(a("g",i),c),m)))
N = V(N0)
I = L("x",D,"x")
def lengths(t):
    ns = list(step(t))
    return sorted(k+1 for s in ns for k in lengths(s)) if ns else [0]
for src,dst,ls in [(a(v,i),N0,[3]),(wrap(a(f,a(f,"g"))),N,[5,5]),
                   (V(P("y",D,B(i,a(I,"y")))),N,[1])]:
    b = raw(src)
    vs = closure(b)
    assert {x for x in vs if not list(step(x))} == {raw(dst)}
    assert lengths(b) == ls
    print(len(vs),sum(len(list(step(x))) for x in vs),ls)
```

## Outcome and next obstruction

Independent review checked the block readback, the two orders of contraction, the use of B with the binder open and the forcing argument including the version with both assignments sorted. A first version used (6) of the preceding note and applied the changing function to j in the subject. A second used F (F u) w, adding one contraction. The displayed version keeps the function under h, as suggested in review.

Any successful infinite two-branch display would refute EP and hence require a failed instance here. None of the three finite graphs in the negative construction could itself sustain that display anywhere, even inside a reduct. Every subterm normalizes, and persistence to normal form would require an infinite chain of strict subterms. As in the paired-binder test, this argument concerns extraction from the particular term. It proves no general finite escape.

The remaining question can be put entirely inside m(i). At y:A₁ the R sorting of B(i,y) is available by the second-step bound and inversion. A₁ and D₀ separately have R sort e. After the first internal contraction, can one remove (λx:X.x) w inside the declaration of y while keeping **any** R sorting of B(i,y) in the changed context? Both X and w are local variables. The answer must survive using y at s,t,e, where the old and new forced assignments involve the entire original supply. A uniform affirmative answer on the Seven inputs would settle historical EP by test two. No such transport proof or failing input is known here. The [printed rule](../research/claims/C001.md) remains separately refuted.
