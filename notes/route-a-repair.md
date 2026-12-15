# One search for all 60 remaining two-sort conflict tables

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Replay](../experiments/route-a-closure/repair.py) · Informal. [Historical EP](../research/problem.md) remains open.

**Search for loss of every sort.** In each of the [60 tables](route-a-forced.md#from-72-tables-to-60-for-conflict) the following is necessary and sufficient for failure of EP **in that same table**, regardless of which [C085](../research/claims/C085.md) alternative started it. These 60 are the candidates for Conflict only. They do not exhaust possible failures of EP.

* Find two R-sorted terms U,W in one context Γ. Expose the first product of W by weak-head reduction, W ⇝ Πx:A.J, and exhibit a join of U and A.
* In Γ,x:U exclude **every R sort on every reduct of J**. Keep U fixed. Any one successful sorting discards this input.

This is [Pair](../research/claims/C019.md) with [codomain extraction](../research/claims/C055.md). Any reachable product is below the [first](../research/claims/C038.md). Conversely any reduct of J can be used in the assigned product, reducing just A and the assignment of x to their join. A negative certificate gives the ordinary judgment Γ,x:U ⊢D J:q by soundness on W, subject reduction, inversion and ordinary context conversion. Both historical endings at q require R at q itself. No further assumption about normal forms is needed.

## Why a conflict suffices to start this search

Write ijk for a product rule, i→j in a term for an unused binder. A row s accepts r if some sru exists. By [Companion.sufficient](../formal/FrontierResearch/Companion.lean#L60-L66), if EP fails and Pair holds, there are R sortings U:p,V:q in one context with U ≡ V, a rule sqt, and **no** reduct of U with any R sort accepted by s. Thus s rejects p. This is the contrapositive of the sufficient condition. We may forget its extra inhabitant. No change of sort on an unchanged assignment is assumed.

All 60 tables have both sorts available as declarations and one missing input pair each. For every supported cell s,q in the incomplete row try [C051](../research/claims/C051.md) with a fresh variable N:s. In 56 tables there are e:u and rules tuv, qew. Put

    k : (N → V) → e            W = Πy:V. k (λd:N.y).

The remaining four need one more parameter in this construction. Choose L:r fresh, with rtj, juv and qew. Put

    k : (L → N → V) → e        W = Πy:V. k (λc:L.λd:N.y).

In 1566 and 3606 use s=q=t=e=0 and r=j=u=1. In 2151 and 2166 interchange 0 and 1. The rules give k a valid declaration and W an R sort. Weaken the given U,V as needed. The body J under x:U is normal and has the same display with y replaced by x. An R sorting would type the argument of k. Invert through the introductions, including any trailing assignment reductions, to get N:s and an R-sorted assignment of x at a sort accepted by s. By lookup that assignment reduces from U. The path cannot introduce the extra names. [Strengthening](../formal/FrontierResearch/Thin.lean) removes d, any c, x, k and the fresh variables. This contradicts the exclusion. Thus Pair would fail after all.

## How small can the failed subject be?

**In any one specification**, failure is equivalent to an ordinarily typable normal subject with no R assignment, in an R-valid context, of one of the forms

    λd:N.f x             λd:N.y

where d is unused and N uses just variables declared at literal sorts, literals and unused products. The declarations can be arbitrarily large. For two sorts the subject needs at most **seven nodes**, counting each constructor and leaf once, including annotations. With an outgoing axiom on every sort, five suffice.

* If Pair fails, use the first test above. The exposed product has ordinary formation inputs s,q. Under x:U, f:W, ordinary typing gives f x:J by converting x to A. Choose N of sort s as below. The first lambda forms in D. Any R typing would sort an assignment of f x by inversion under d. Remove d and the extra variables by strengthening. This contradicts failure of Pair.
* If Pair holds and EP fails, retain the **actual** domain A:s from a failed [C002](../research/claims/C002.md) introduction. In the context including its binder, the intended body type V has R sort q. By [Companion.sorted and obtainOne](../formal/FrontierResearch/Companion.lean#L18-L51) the body has an R assignment U ≡ V with an R sort. This includes the bare-sort case. Any reduct E of U sortable at an input accepted by **any R sort of A** would repair the introduction by reducing the body's assignment to E. Take fresh y:U and choose N:s with only sorts available on A. Ordinary conversion gives y:V. The second lambda forms in D, whereas R inversion and thinning would give precisely such an E.
* Conversely EP gives an R assignment in either historical ending.

For an R-sorted A use the [normal domain construction](../research/claims/C051.md#proof-of-the-first-assertion). The first case needs only D A:s and asks only for s. If s has an outgoing axiom use a fresh variable declared at s. Otherwise lookup and application cannot give s, since their ordinarily sorted assignments would reduce to s, forcing an axiom. A lambda cannot have a sort. Reuse a literal or recurse on the two actual product inputs, replacing dependence by an unused binder. Make all fresh variables independent. This proves existence by induction on A.

**Finite domain search.** Record the set of all R sorts of each N. Start with the nonempty axiom rows and singleton sets for variables at sorts with an outgoing axiom. Close under all outputs from a pair of sets, discarding empty answers. This is exact by product inversion and weakening with fresh unused binders. For a required s keep only inclusion-minimal sets containing s. Shrinking the set while retaining s preserves either failure argument. The script compares this closure with literal typing of atoms and all single arrows between atoms. In 256 tables no set exists, in 3,398 atoms suffice, and in 442 one arrow suffices for every needed set. Requiring this for all sets fails in 74 tables. In 225, for example, {1} needs a product and {0,1} needs a further product. Either required sort already has a singleton choice. This bounds N by three nodes.

## One selected contraction with a normal result

There is a second way to search from positive R data alone. It also applies outside those 60. Use a finite table with an outgoing axiom on every sort. For each q require some s,t,e with

    sqt       qtr for some r       e:u and tuv for some u,v.

Also require such a choice retaining **s and q** for every supported cell s,q in an incomplete row. Of 4,096 two-sort tables, 1,385 pass. In 1,369, including all 60, the same e works for all required choices.

Choose Γ ⊢R U:i and Γ ⊢R W:j, and Γ,x:U ⊢R B:q with W ≡ Πx:U.B. Take a fresh N:s and work in Γ,N:s,x:U,f:W,k:(N→B)→e. Then EP for this table is equivalent to the right side always having some R type.

    k ((λz:B.λd:N.z) (f x))    →    k (λd:N.f x)

**Positive input.** The projection has type B→N→B by sqt and qtr. The call f x has an R assignment convertible to B by exposing W and joining domains. Join this assignment with B. Reduce only the first domain of the projection's assignment and the argument's assignment to the join. Thus the argument of k receives N→B exactly and the left side has R sort e. EP would give the right side precisely e by ordinary subject reduction. There may be other redexes in B.

**Lifting with a changed subject.** For each possible result sort q add independent parameters P:s,c:P using a choice above. With R b:C, C ≡ B and R B:q, the preceding projection followed by c gives

    ((λz:B.λa:P.z) b) c : B       in R, reducing to b.

This works even with no rule on q,q. No R sorting of C or the join is used. For any D m:T and an R-valid context on corresponding variables with pointwise convertible declarations plus these parameters, construct m′ ↠ m with R m′:T′ and T′ ≡ T. Only wrap lambda bodies. At a literal result reduce T′ to that literal.

Induct on the D proof. Use current declarations at lookup and restrict to the earlier prefix at weakening, then weaken back. Axioms persist. At products use the lifted domain to extend the context before lifting the body. At a lambda lift its product premise first. The product stays a product Πx:A′.B′ since only lambda bodies are wrapped. Inversion gives R B′:q under x:A′. Use the induction hypothesis on the original D body under x:A, choosing the R target extended by x:A′. This is permitted by A′ ↠ A. It gives b′:C with C ≡ B′. Apply the projection formula and abstract at that very product. At application join the lifted function assignment with the original product. The join is a product. Join its domain with the lifted argument assignment as above and apply. The result converts to the desired instance since that argument reduces to the original. Conversion needs no change. Parameters can all be placed first. This proves existence of an R-sorted **expansion** of an ordinarily sorted term. The original may still fail.

**Converse.** If Pair fails, take U,W,J from the first test. Lift D J:q under x:U to B:q in R, including the parameters in Γ. Then W ≡ Πx:U.B. Any R typing of the normal right side gives a typing of the lambda. Invert it to get a sorted assignment of f x. Remove the unused declarations as above. Equivalently, its assignment is below J by first-product projection, and the sorting descends by strengthening. This contradicts the test. If Pair holds but EP fails, use the incompatible U:p,V:q above. Pick fresh X:i where ipj exists by the choice at p. Use X in the role of the argument domain, W = X→U and B = V. Use a choice preserving s,q. A typing now sorts a reduct of U at an input accepted by s, again impossible.

## Tests and limits

Run `python3.12 -B experiments/route-a-closure/repair.py` with Python 3.12.5. No sampling. Two table enumerations agree. A first test transposed f and x in de Bruijn indices. The exact assignment check caught it and the replay uses the corrected order.

* In 359 use X:0,N:1, U=(λz:1.z) 0 and V=(λz:0.z) 0. With x:X, f:X→U, k:(N→V)→0 the only assignments of f x are U and 0. Row 1 rejects the sole sort of U. The projection supplies N→V, while the normal lambda receives only N→0. Reducing k's assigned domain gives the final application. The script also tests projection at the missing diagonal. Across 5,376 finite examples the literal and batch checkers accept both sides, including 652 incomparable return and projection annotations. The 60 tests of W and 60 broken joins check the normal assignment separately. A broken join gives no ordinary seed.
* For 26 choices of table and a with a:a and aaa, split the [C018](../research/claims/C018.md) loop X ↦ X→X at each distinct direct contraction versus its first unfolding. These terms cannot normalize since every finite product depth is exposed. Add one arrow on either side with a literal or declared type as sibling. Of 2,704 tests, 1,612 had the required R sorts p on the left and q on the right for the incomplete row. Confluence gives the join. On the left 1,248 already had q. Following the loop child recovered q after 1, 2, 5 or 6 steps in 20, 248, 8 and 88 tests respectively. This search allowed 16 steps, 32 assignment choices per lambda and 60,000 generator queries per batch.
* In 3193 use [the delayed stream](route-a-forced.md#a-candidate-and-its-falsifier) U = Eⁿ(V₀) and V = (λz:1.z) Hⁿ(V₁→0). Both reach Hⁿ(V₁→0) of sort 1. Use U,V both in the Pair construction and as the return and B of the projection test. At n = 0,1,2,4,8,16 the 32-choice search with 40,000 queries missed both normal results from n = 2 onwards. Directly following n+6 steps on U and one on V restores both at the common reduct. A cutoff is unknown.

**Open.** Can the first product of W have a body that loses all R sorts under x:U? Try a dependent body applying x as a function, with U and the written domain reducing to a common term. The current loop search varies those domains but uses x as data.
