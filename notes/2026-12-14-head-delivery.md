# Exact application and substitution in the sixth-round test

14 December 2026 · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/5cb0e241670d11b75952985c12b02ce43948161c) · [Independent checks](../reviews/head-delivery.md)

Take a normal term with a free variable. Substitute a looping application for that variable under a lambda. The new term may never have a normal form. It may never even reduce to an application of normal terms. We prove that a class of such substitutions still works in the [C107 comparison](../research/claims/C107.md), assuming [Six](../research/claims/C103.md).

**Two separate restrictions of C107 are each equivalent to Six.** One restricts the predicate p. The other restricts the call p r. Both allow finite trees of dependent applications and repeated simultaneous substitutions in normal judgments. A checked predicate in ★ meets both restrictions but has no normal form. Neither Six nor historical expansion postponement (EP) follows from this result.

## The two tests

Use [ordinary typing D and reduction-only typing R](../research/problem.md). Assume e:e and the product rules (s,e,e) and (e,s,e) for each s. Fix any lower bound on local length in Six. Write ↠ for compatible β reduction, including in annotations, and ⇝ for weak-head reduction. As in C107 use

    B  = ΠX:e.(X → e) → X → e
    r′ = λX:e.λF:X→e.λy:X.F ((λv:X.v) y)
    r  = λX:e.λF:X→e.λy:X.F y .

Given ⊢R p:B→e, p r′ ↠ e→I with I having an R sort, and p r ⇝ e→L, the comparison asks whether **some reduct of L has some R sort**. Both arrows here denote nondependent products. The weak-head path stops at the first product.

Define [Closure](../supplements/head-delivery/HeadClosure.lean) in a fixed context Γ by finite derivations.

* Start with a normal m of ordinary type T where T has an ordinary sort. T may contain redexes.
* Apply f at Πx:A.B to a at A, obtaining f a at B[a/x]. Allow conversion to an ordinarily sorted type.
* Take any normal R-valid telescope Z and normal m and T with Z ⊢R m:T and Z ⊢R T:s. Use an ordinary substitution σ into Γ. For every lookup x:A in Z require a Closure derivation for σ(x) at Aσ. Obtain mσ at Tσ. Here lookup includes the weakenings into the whole telescope.

[Test](../supplements/head-delivery/HeadPredicate.lean) requires some reduct of p in Closure at B→e. **Call** requires some reduct of p r in Closure at e. A normal form of p suffices for Test by ordinary subject reduction. Test implies Call because r is normal. Under Six, Call implies that L is [Generated](2026-12-14-neutral-reflection.md) and has an R-sorted reduct. The positive argument uses only the typing of p and the weak-head path at r. Conversely, either restricted comparison includes the weakly normalizing predicates of C107, giving Six.

In Ω⁺ take G to mean EP for every system. In ★ take G to mean EP for ★. Applying `restriction` to the corresponding C107 theorem gives

    G  iff  Six and the comparison for every p failing Call.

## Why the exact term matters

An expansion of m with a sorted reduct does not by confluence alone give a sorted reduct of m. We therefore arrange to hand the **exact** m to an arbitrary continuation K by weak-head steps. This also keeps dependence on m in the result type. Define

    G(T,m)    = ΠP:(T→e).(Πx:T.P x) → P m
    give(T,m) = λP:(T→e).λK:(Πx:T.P x).K m .

A [program](../supplements/head-delivery/HeadProgram.lean) for m at T uses its own normal telescope Z, normal U and d with Z ⊢R U:e and Z ⊢R d:U. Its supply σ into Γ consists of normal actuals at R assignments convertible to the specialized lookup types. Require Uσ ≡ G(T,m) and, for arbitrary raw Q,K,

    dσ Q K ⇝ K m .

The reduction can stop there even if K is a lambda. This internal supply differs from the ordinary substitution in Closure. The latter may use actuals with no normal form.

The following steps assume Six in the form ClosedSpecializes and a [covered context](2026-12-14-neutral-reflection.md), which includes the empty context.

1. **Move a program.** [Cast](../supplements/head-delivery/HeadCast.lean) from Z into an independent normal telescope Δ with supply τ. Let Δ ⊢R X:e be normal with Uσ ≡ Xτ. Put C = ΠZ.U and add h:C→X. Use h (λZ.d), a normal neutral term. Supply h with λF:C.F σ, applying F to the actuals in order. Neutral reflection gives a sorted reduct V of Uσ. Thus the actual has R type C→V and is normal. After substitution the head contractions deliver precisely dσ. The cast only needs targets sorted by e.
2. **Apply.** [Move both programs](../supplements/head-delivery/HeadTree.lean) into a common telescope with normal neutral representatives F and M for the function and argument at Πx:X.Y and X. Their instances reduce to f and a. These representatives serve as type indices. [Run the first program](../supplements/head-delivery/HeadApply.lean) with question λu.G(Y[M/x],u M). In its branch for u, run the second with question λv.G(Y[v/x],u v) and branch λv.give(Y[v/x],u v). The generic calls have neutral heads. The applied programs actually return f and a, so the final continuation receives f a. The same construction works recursively for application trees with normal leaves.
3. **Substitute.** [Induct on Z](../supplements/head-delivery/HeadSubstitution.lean). At a last declaration x:A, use the normal term λx:A.give(T,m) at Πx:A.G(T,m) over the earlier telescope. Apply the resulting program to the program supplying x. Its answer f reduces by a head step to give(Tσ,mσ). [Flatten](../supplements/head-delivery/HeadFlatten.lean) by moving to generic representatives of Tσ and mσ and taking a constant question with the identity branch. This exposes f, then give, then the requested value, without reducing under the continuation. The empty telescope uses the normal leaf theorem.
4. **Read a sort.** For m ordinarily of type s with an axiom s:t, [ask](../supplements/head-delivery/HeadGenerate.lean) the constant question λx:s.e with branch λx:s.Πu:e.x. The specialized normal term exposes Πu:e.m. Follow that product at e by neutral reflection to obtain Generated m. The same operation at the first product of p r yields Generated L. Generated is closed under taking predecessors. Six supplies the sorted reduct. A program at a literal sort s itself forces an axiom for s, by ordinary reduction and two product inversions. For an application tree at s the normal leaf case can also be handled directly without an axiom for s.

## A check outside weak normalization

In ★ let a be the [C018](../research/claims/C018.md) seed. Take p = λz:B.z ★ (λx:★.★→x) a. At r′ retain the inserted identity on a. At r the result is ★→a. Both results have the required sorting. The seed has no normal form and occurs under a variable head in p, so p can never reach an application tree with normal leaves. Yet developing the operands of a separately 13 and 3 times gives such a tree. Substitute it into the normal template with a variable in place of a. [This proves Test](../supplements/head-delivery/HeadControl.lean) without assuming Six.

## Two necessary conditions for loss

* [C107](../supplements/head-delivery/HeadFinal.lean). Under Six, suppose the comparison premises hold and L has no R-sorted reduct. No reduct of p, p r or L has a program or Closure presentation at the indicated assignment. For L this holds for **each** sort assigned to L in D, and such a sort exists. No reduct of p r or L is Generated. For all three terms, every reduct contains a lambda or product reachable by following only application edges whose domain or body has no normal form. The location can vary. The implication goes one way.
* [C104](../supplements/head-delivery/HeadLoss.lean). Use the prescribed Long test with normal Z, closed supply σ, at least two local declarations Δ, and the R typing at e of the product over Δ with the prescribed tail. Under Six, if round k has no R-sorted reduct, there is **one fixed** local declaration A with older locals Γ. Specialize the parameters of A, leaving Γ bound, then take k complete developments. No reduct of that expression is an application tree with normal leaves. Otherwise, if all domains reached such trees, recover their exact sorts in sequence, extend the context by Generated declarations, narrow the rest in D and type the normal tail. This restores the product using the original rules. This argument neither excludes Closure for the selected domain nor asserts that this domain itself is lost.
