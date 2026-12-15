# Which comparisons can force a head display?

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7752420421) · [Historical problem](../research/problem.md)

## Plan

Start with the [two reductions on the assignment](2026-12-15-when-the-next-domain-uses-the-argument.md#seventh-test-use-as-many-rounds-as-needed-on-a-declaration). Test whether one can leave the **subject** unchanged, in particular the literal receiver of an [infinite display](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation). Try to keep only the comparisons forced by lambda returns and the operands actually applied to them. Check product parameters still free and the actual identity argument of a wrapper separately. Compare [C117](../research/claims/C117.md), [the previous comparison analysis](2026-12-15-conversions-needed-by-the-probes.md), [C106](../research/claims/C106.md), [C089](../research/claims/C089.md) with unbounded suffix and [the paired-binder test](2026-12-14-head-test-limit.md). Pivot within eight unsuccessful tests.

## First test. Exact transport of the subject

Use R for reduction-only typing, D for ordinary typing. No assumption on the specification. Write ↠ for ordinary compatible beta reduction, including zero steps. Start with a finite set F of fixed free variables. A c step contracts a redex if the parameter is unused or the annotation is normal with free variables only in F. Use compatible reduction and always bind fresh outside F. Put

    T ≤ U     iff     T ↠c Z    and    U ↠ Z    for some Z .           (1)

The two sides need not be typed. From [the development J](2026-12-15-when-the-next-domain-uses-the-argument.md#two-kinds-of-reduction) we have

    T ↠c Z    and    T ↠ V    imply    Z ↠ Z′    and    V ↠c Z′ .      (2)

Thus (1) is transitive. For T ≤ U ≤ V, apply (2) at U to the two paths it supplies. It also follows that one can reduce T at will on the **left** of (1) and start U higher up on the right. In addition,

* If T has R sort p and T ≤ U, there is an R-sorted T′:p with T ↠c T′ and U ↠ T′. Indeed choose a sufficiently late J iterate of T. Keep the entire context fixed.
* If Πx:A.B ≤ U then U reduces to Πx:A′.B′, where B ↠c B′. For any a we have B[a/x] ↠c B′[a/x], since x is outside F.

Consequently, if each variable of a generic R proof w:W can be supplied by σ with an R assignment U satisfying Aσ ≤ U for its lookup type A, we obtain

    wσ : V   by R       Wσ ≤ V .                                      (3)

Assume the target R-valid. In comparison with (5) of the previous note we now require exact subjects at lookup and get the exact subject everywhere. The exact subject and the resulting exact sort at a sort goal are also consequences of [C117's comparison](../research/claims/C117.md#the-comparison-and-the-repair-proof) for the fixed-prefix case. Closed normal domains and deletions already support the individual marked steps there. Here (1) keeps a particular restricted reduction path from the requested assignment. C117 Fits alone does not give such a path.

**Proof.** Use lookup leaves as before. Reduce on the left at an assignment reduction. At any literal sort obtain exactly that sort by reducing the returned assignment. Thus adjoining a sorted declaration works with the very domain after substitution, and product formation works. At application use the product property above, join the domain and the assignment of the operand by ordinary confluence and reduce just the assigned domain and that operand assignment. The resulting return has the required comparison. At introduction the induction on formation sorts the actual domain and open return exactly. If the body has assignment U and the required open return is B with B ≤ U, use the sort property to obtain B′ at the required sort. Reduce U to B′, introduce the lambda, then use Πx:A.B ↠c Πx:A.B′, retaining F under the binder. All other rules are immediate.

In particular at (7) of the [first unmatched lookup](2026-12-15-when-the-next-domain-uses-the-argument.md#eighth-test-the-first-lookup-outside-this-argument), R transport preserves the **raw** sort when every lookup passes. For Five it gives some R assignment, for Seven the same e. No bound on the target length is needed. A lookup test in isolation does not have to know whether the entire specialized declaration is flat. Conversely flatness can handle many reductions excluded by c. The comparison test below will allow specific substitutions for free variables which are still to be used as arguments.

## Second test. Put the asymmetry just at the introductions

Use **trees** with generation data in ordinarily valid contexts, keeping bound names distinct. Context validity is separate. The leaves are lookup and the sort axioms. A product has its component trees at their sorting judgments and the specified formation rule. Their indicated assignments can be convertible to the required sorts. A tree at a term t supplies an ordinary type N(t), as follows.

* Keep the declared type at a variable, the indicated output sort at an axiom or product.
* At λx:A.b include the ordinary formation proof of Πx:A.B with trees at the two component sortings. Take this product as N. Include also a tree on b with N(b) convertible to B under x:A.
* At f a use the **first** weak-head product Πx:D.E of N(f) and take N = E[a/x]. Require N(a) convertible to D.

Use well-scoped ordinary typings at all nodes. The same term may have different trees at different occurrences. Ordinary D proofs supply finite trees by generation through the conversions, taking the lambda's actual formation premise. In the application case the ordinary typing of the function at a product gives the first product by confluence and weak-head standardization. It has a sorting by correctness, subject reduction and ordinary product generation. Its fields are convertible to those of the product used in the application, so one may give the function this type and the operand its domain. This gives the required ordinary typing and comparison at the parent. At all nodes with a required sort the new assignment convertible to that sort gives the ordinary sorting by reduction of the assignment. If this assignment is not literally the sort, correctness sorts it or makes it a literal sort, so the ordinary change is legal. None of these ordinary auxiliary proofs is inserted as a fresh recursively tested tree. We merely retain the indicated trees of the given component proofs, using arbitrary ordinary comparison at all the specified places.

Keep F fixed and assume R validity of the root context. Test at **each** lambda in this finite tree, including the extra formation trees, just

    B ≤ N(b) .                                                        (4)

Then t has its **unchanged** subject with an R assignment U satisfying N(t) ≤ U. Prove by induction as for (3), using transitivity at (4) and (2) to pass to the first product at an application. At each extra sorting tree the ordinary label converts to the required literal sort, hence so does the R assignment, giving the exact sort by reduction. The function and argument may use entirely different proofs of their domain comparisons. We do not test those conversions at all.

An immediate use is to obtain an R assignment **convertible** to any initially requested D assignment on this proof. Reduce the two assignments to their join for the conclusion before a possible final expansion. An ordinary sort is recovered exactly. To use this as a sufficient criterion for historical EP in a whole table require passing trees also for the declarations in order, and for ordinary sortings of nonliteral requested assignments used at the last expansion. The latter exist in D by correctness. This distinction is immaterial at a requested literal sort.

This is a sufficient test even though arbitrary D conversions may have been used on the way to the B in (4). It differs from [restricting conversion throughout a proof](2026-12-15-lambdas-in-assignment-comparisons.md). In particular we will keep the free variables of many of the component trees fixed independently of one another.

## Third test. Ask what will enter an open annotation

We can do better at a lambda supplied **in the given subject**. First allow a restriction on c. Take any collection G of normal expressions with free names in F, up to bound renaming. Permit a contraction when its annotation belongs to G or it deletes the binder. Denote that reduction by →G. All of tests one and two hold with this relation. The only stability needed beyond erasure is that an accepted annotation is unchanged by any internal reduction or substitution fixing F. This includes the developments of the R proof, with free names of F still free wherever their occurrences are retained. Denote (1) with this test by ≤G.

Consider a pair of scopes, before and after plugging some actual terms for **free** names. Let τ be this substitution, extended by identity, avoiding capture. Take G in the later scope. In the earlier scope choose a set H of normal annotations with free names in some fixed set F₀ there, subject just to the following check at members L of H.

    Lτ ↠G M      for some M in G .                                   (5)

Then for terms T,U in the earlier scope,

    T ≤H U       implies       Tτ ≤G Uτ .                            (6)

Indeed it suffices to transport an H path. A deletion stays a deletion. At a selected root (λx:L.b) a first reduce Lτ to the indicated M under the lambda. Then contract. The annotation has been thrown away, giving exactly the required instance. At an interior location the same argument works by compatibility with weakening. Bound names of the terms are fresh for F₀ and all the substitutions. The unrestricted side of the comparison simply substitutes.

This is a finite witness condition on a **given finite use** of membership. One may use the maximal set defined by (5), with G itself defined from an even later substitution. A membership proof then records the necessary finite reductions and memberships at smaller depth. We claim no decision procedure for nonmembership. For identity on the free names one can always keep the old test. When G accepts every normal annotation on the later fixed names, (5) works for all the normal expressions on an earlier set mapped to normal non-lambdas on those names. It also works selectively, for example at L = f e with f supplied by λv:e.v, giving M = e. This second possibility allows the normal annotation in the earlier scope to contain an application of a variable which really receives a lambda.

## Fourth test. An actual call

There are two demands on a tree in an R-valid context.

* A weak demand asks for an R typing at **some** assignment convertible to N.
* A demand with G asks for an R typing with N ≤G U for its assignment U.

Always start weakly. Use weak demands for the component sortings of products and of introduction products, and on the operand at application. Supply any required extension using the exact answers at the literal sorts. At an ordinary application pass a G demand on the result to the function, or a weak demand if the result is required weakly. A weak function answer suffices then. Indeed expose a product of its assignment by confluence with the calculated one, use the domain join and ordinary substitution in the return **comparison**, with no comparison demand left.

At an ordinary lambda pass G to the body if the result is required with G, keeping x outside its fixed names. For a weak result pass the collection of **all** normal annotations on the enlarged free scope, including x. Test (4) with the collection passed to the body. In the weak case just take the indicated sortable reduct of B and introduce. There is no need to lift this new comparison through the product. This explains why x was allowed to count as fixed.

At a literal redex (λx:A.b) a there is another rule. Keep its formation and operand premises with weak demands. Its N is B[a/x] by definition. For a weak demand on the application, use any weak answer for the lambda as above. For G on the application, pass to the body of the lambda the collection H in test three with **all** current free names including x as fixed, and τ substituting a for x. Test (4) at this H. Thus even a nonnormal, nonterminating a can be used, provided the particular (5) tests needed pass.

**Correctness.** The ordinary rules follow from test two and the described weak cases. In the extra rule we have in the open scope B ≤H U at the R assignment U obtained for b. Obtain B′ with the required R sort, U ↠ B′ and B ↠H B′. Give λx:A.b the R assignment Πx:A.B′. The actual operand has an R assignment convertible to A. Join at the domain and keep the entire return, so the unchanged application has type B′[a/x]. This compares as required by (6) or directly by (5) on the path from B. This proves the assertion by induction, skipping only the matched lambda step in the extra rule. All formation proofs still receive tests on their own lambdas. In particular the rule makes no demand on the behavior of arbitrary substitutions for x when there is just one to be used.

A simple separation in ★ concerns the body comparison. Use

    λX:e.λf:(X → e).λz:X.λr:f z.r

with B = f ((λv:X.v) z) saved at the **last** binder. Lookup of r gives f z. Its formation proof is available directly in R. If all enclosing binders are kept outside F from the start, the comparison B ≤ f z fails. The only step in B has the wrong annotation and f z is normal. At a weak demand on the whole expression the first binder X can be fixed, so the check passes. This concerns the given tree. A different tree can simply save f z.

### Several arguments together

For a literal sequence

    (λx₁:A₁.…λxₙ:Aₙ.b) a₁ … aₙ     with n > 0

one can use a single instance of test three for the simultaneous substitution of the written a's. Use an introduction tree with the **literal nested products** of these domains ending in B. Thus each inner lambda's introduction product is the saved return at the preceding one. This can always be arranged in ★ using the given B and its sorting under the binders. In an arbitrary table keep this condition on the introduction proof, including its formation rules. The calculated N of the expression is B with all these parameters supplied. Indeed as long as a next application is needed a literal outer product remains. Keep the actual operands and all domain and final B sortings as weak tasks.

For a demand G pass the collection H for this simultaneous substitution to b, testing (4) just at B. Use the resulting B′ and form the product chain from the inside out with the **same** formation rules. The binder domains need no change. At the applications, use domain joins with the weak answers, retaining the remaining literal chain with the actual operands instantiated. This gives B′ instantiated, as required. With a weak demand at the end, allow all normal annotations on the enlarged free scope at b. The same proof works without any check on the substitution in this case. Extra arguments after the n can use the ordinary rule above. This argument does not cover an intervening abstraction around a partial application. See the [balanced example](2026-12-15-actual-applications.md#third-test-can-a-balanced-sequence-use-just-its-first-check).

**Scope.** When asking for the original subject, it makes a difference whether the lambda with a newly assigned type has already been applied in that subject. Even at a single application it would be incorrect to infer (6) from normality of L alone. In the displayed comparison substitute the closed product J′ of [C106](../research/claims/C106.md) for X, leaving f and z free. No step within J′ is eligible, and J′ is not normal. Thus the changed B has no eligible step, whereas the other side f z is normal. The conclusion of (6) fails if one were to accept X solely because it is currently normal. This concerns the sufficient condition, with no assumption of an actual EP failure.

## Fifth test. A single open annotation already decides the question

Here is the strength of **one** exceptional check (5). Use the e of Ω⁺ for the universal problem, or the only e of ★ for EP in ★. Write

    I(V) = λv:V.v
    B(X) = Πf:(X → e).Πz:X.f (I(X) z)
    N(X) = Πf:(X → e).Πz:X.f z
    J′ = ΠX:e.B(X)                      J = ΠX:e.N(X)
    D₀ = J → J′                         i = I(J).

These closed types and the identity are from [C106](../research/claims/C106.md). Use the **normal** one-variable context h:J, with no change of declaration. The variable h will be used just once. Put

    p = λX:e.h X .

For any x:D₀ ⊢R C:e form

    F = λx:D₀.e → C
    t = λd:e. p D₀ F i e .

All unused weakening is implicit. The quantifier on C allows all the unbounded local suffixes in the C106 loss, including their types and internal reductions.

**Theorem.** Each of these implications, asserted for every such C, is equivalent to the corresponding historical EP.

1. t has an R typing.
2. Some reduct of t has an R typing.

Moreover t has a tree passing test four at **every** comparison except for one instance of (5) on the normal variable X. Its future input is the fixed D₀, with exactly one redex, a normal form and R sorts for both. Consequently it suffices for EP to admit this one exception on these trees with a weak root answer. This is a sharpness result for the use of an actual argument. It does not propose changing the definition of R.

### The tree and its single comparison

Any given R proof can be used in the generation trees with each calculated N reducing by ordinary reduction to the given assignment. Use its introduction products. At a conversion by reduction compose, and at application the first product of N reduces to the product used by R, by head factorization. Substitute the unchanged operand. The other cases are immediate, including the formation trees. Thus every (4) on such a proof can keep **its left side unchanged**, for any collection G. This observation applies also to R proofs used as independent weak premises.

Use the ordinary introduction product **J′** for p, by conversion under λX:e. At its body h X the calculated N is N(X). The only step on the left of

    B(X) → N(X)

contracts the displayed identity with annotation X, argument z and no application to z inside that identity. This step is possible with X fixed. Its existence in D uses the ordinary sorting of B(X), available even in R. The later operands F,i,e use only application. Because p has been given J′, the calculated assignment before the last e is F (I(D₀) i), and the first product of this has return

    C[I(D₀) i/x] .

This expression has R sort e. Indeed i has R assignment J → J, reached from D₀ in one step, so I(D₀) i has **exact** assignment D₀ by reducing only the domain in the assignment of I(D₀). Use exact R substitution into C. This supplies the sorting premise at d with no change to the calculated return. The domain and operand proofs use R, including F at D₀ → e. All comparisons other than the one at p therefore pass, irrespective of the behavior of C under further reduction.

The lambda at d requires a comparison at its body. This demand passes down the operator applications to p D₀. At that pair the open check on X requires D₀ to reach a permitted normal annotation. Its unique possible step uses an X bound **inside** J′ and does not delete the binder of the identity. The step is not permitted. No other join in the open comparison is possible, since N(X) is normal. This identifies the missing test in this presentation. The fact that a different presentation might bypass the check is precisely part of the problem.

### Pointwise proof and generalization

In fact take **any** closed A:e by R, a closed a with an R assignment convertible to A, and x:A ⊢R C:e. Replace D₀ by A, i by a in F,t. We have

    some reduct of t has an R typing
       iff   C[a/x] has an R-sorted reduct in the empty context
       iff   t has an R typing .                                     (7)

Now introduce p at J by R. The body after supplying A,F,a,e has exactly assignment C[a/x]. Join at the domain when supplying a and use the first product at F a. A sorted reduct permits the lambda at d by reducing the assignment and using the mixed formation rule, which proves sufficiency.

Conversely every assignment of **every reduct** of the body reduces from C[a/x]. Track the assignments through p A, including either retaining or contracting its root. For the former invert the introduction of p. Its open body h X can only have assignments below N(X). For the latter the operator is h, at J. Either way no reduct of p A can itself be a lambda. Further applications therefore retain all their argument positions. Invert them in turn using the first product in the tracked type at each call. This works even if the argument is also reduced, since one may reduce all its copies in the assignment. It gives first the product over z, then F a and finally the required C[a/x] as successive upper bounds. Invert the lambda at d in a typing of a reduct and instantiate the unused variable by e. A returned assignment is itself R-sorted, and strengthening removes h. This proves necessity. The outer domain e stays fixed.

For A = D₀, a = i the left-to-right failure in C106 gives a C with C[i/x] permanently lost whenever the corresponding EP fails. Conversely EP sorts C[i/x] exactly by ordinary subject reduction from C[I(D₀) i/x]. This proves both assertions. In particular the barrier concerns **accepting a normal form reached by an arbitrary step** in (5), even though the step itself keeps the sort of the annotation. Applying the same exception with the fixed normal J → J in place of D₀ would already pass the original check, with i having the exact type.

### Lean check of the critical implication

Here is the stdin check of both directions of (7) and the two equivalences for assertion 2. The implication from assertion 2 to assertion 1 for each input also follows from the displayed introduction in the proof of trialExact. The profile test, the construction of the D tree and its single exceptional comparison are ordinary arguments.

```lean
import FrontierResearch.FixedPredicateTests
namespace FrontierResearch.FixedPredicate
open Tm Regular NormalTelescope TwinStream
open HeadCall (Recover)
open SingleChange (SomeSort)
universe u
variable {S : Type u} {P : Spec S} {e : S} {A a C F : Tm S}
def repeatAt (e : S) : Tm S := lam (sort e) (app (var 1) (var 0))
def trialCall (e : S) (A a C : Tm S) :=
  app (useAt (repeatAt e) A (family e A C) a) (sort e)
theorem repeatTrack (r : Rules P e) :
    Track P [simple e] (repeatAt e) (simple e) := by
  apply abstraction
  intro X _
  exact Track.neutral (variableAt (secondVar (fixed r).2.2.2.1 X)) .nil (varStill 1) (var 0)
theorem trialTrack (r : Rules P e) (A a C : Tm S) :
    Track P [simple e] (trialCall e A a C) (C.inst a) := by
  let T : Tm S := plain (var 1) (var 0)
  let f := app (repeatAt e) A
  let g := family e A C
  have t : Track P [simple e] f (pi (predTy e A) (T.sub (lift (Tm.single A)))) :=
    Track.call (repeatTrack r) (a := A) (Head.nil (m := repeatAt e))
      (Track.neutral (variableAt (SingleChange.firstVar (fixed r).2.2.2.1 [])) .nil (varStill 0) A)
  have s : still f :=
    still.ofHead (g := app (var 0) A) (.cons .root .nil) (still.app (varStill 0) A)
  have t' : Track P [simple e] (app f g) (plain A g) := by
    have z : Track P [simple e] (app f g) (T.sub (two A g)) := by
      rw [show T.sub (two A g) = (T.sub (lift (Tm.single A))).inst g from (sub_sub T _ _).symm]
      exact Track.neutral t .nil s g
    simp only [T, plainSub, sub, two0, two1] at z
    intro n U l d
    exact z l d
  have t'' : Track P [simple e] (app (app f g) a) (app g a) := by
    have z : Track P [simple e] (app (app f g) a) _ := Track.neutral t' .nil (s.app g) a
    rwa [plainInst] at z
  have h : Head (app g a) (dummy e (C.inst a)) := by
    refine .cons .root ?_
    simp only [inst, dummy, arrSub, sub]
    exact .nil
  have k : Track P [simple e] _ _ := Track.neutral t'' h (still.app (s.app g) a) (sort e)
  rwa [inst_ren_succ] at k

theorem reflectTrial {A' : Tm S} (r : Rules P e) (v : R P [A] C (sort e))
    (x : R P [] a A')
    (w : Recover P [simple e] (wrap e (trialCall e A a C))) :
    SomeSort P [] (C.inst a) := by
  obtain ⟨n,U,p,l,u,y⟩ := ContextForce.sortedBody r.ax w
  have z := trialTrack r A a C l u
  have c : (C.inst a).ren Nat.succ = C.inst a := by
    rw [inst, ren_sub]
    apply scope v
    intro i h
    cases i with
    | zero => exact closedRen x _
    | succ i => simp at h
  have f : Red ((C.inst a).ren Nat.succ) U := by rwa [c]
  have g := Thin.drop Tel.nil.valid y f
  have j := f.ren Nat.pred
  rw [Thin.lower] at j
  exact ⟨_,_,j,g⟩
#print axioms reflectTrial

theorem plainTrial {A' : Tm S} (r : Rules P e)
    (d : R P [] A (sort e)) (v : R P [A] C (sort e))
    (x : R P [] a A') (c : Conv A' A) :
    R P [simple e] (trialCall e A a C) (C.inst a) := by
  have s := (fixed r).2.2.2.1
  have w := Tel.nil.valid.extend s
  have u := w.sorts r.ax
  have t : R P [simple e] (repeatAt e) (simple e) :=
    .abs (.app ((w.extend u).vars (secondVar s _)) (.start u)) (anywhere s w)
  have p : R P [] (family e A C) (predTy e A) :=
    .abs (dummySort r v) (predForm r d)
  have y := openBind t (anywhere d w) (anywhere p w)
  rw [plainSub, sub, sub, two0, two1] at y
  have z := applyConv y (anywhere x w) c
  rw [plainInst] at z
  have j : Red (app (family e A C) a) (dummy e (C.inst a)) := by
    have i := Red.beta (A := A) (b := dummy e C) (a := a)
    rw [inst, dummy, arrSub] at i
    exact i
  have o := Has.app (Has.reduce rfl z j) u
  rwa [inst_ren_succ] at o

theorem trialExact {A' : Tm S} (r : Rules P e)
    (d : R P [] A (sort e)) (v : R P [A] C (sort e))
    (x : R P [] a A') (c : Conv A' A) :
    Recover P [simple e] (wrap e (trialCall e A a C)) ↔ SomeSort P [] (C.inst a) := by
  refine ⟨reflectTrial r v x, ?_⟩
  rintro ⟨V,p,l,g⟩
  have j := Has.reduce rfl (plainTrial r d v x c) l
  exact ⟨_,.refl,_,.abs (.wk j ((valid j).sorts r.ax)) (dummySort r (anywhere g (valid j)))⟩
#print axioms trialExact

def TestOneSupply (P : Spec S) (e : S) :=
  ∀ {C}, R P [requestTy e] C (sort e) →
    Recover P [simple e] (wrap e (trialCall e (requestTy e) (fixedArg e) C))
theorem criterionAtSupply {G : Prop} (r : Rules P e) (v : Tests P e G)
    (ep : G → EP P) : G ↔ TestOneSupply P e := by
  have d := (mono r).1
  have x := (mono r).2.2.1
  have c := (Conv.red (monoStep e).red).symm
  constructor
  · intro ok C b
    apply (trialExact r d b x c).2
    have z := instantiate b (delayId r d x c)
    have h := Subject.reduction (Subject.sound z)
      (Root.arg C (Red.beta (A := requestTy e) (b := var 0) (a := fixedArg e)))
    exact ⟨_,e,.refl,Repair.exactSort (Repair.drop (ep ok _ _ _ h))⟩
  · intro f
    apply Classical.byContradiction
    intro bad
    obtain ⟨_,_,_,_,_,_,_,_,l⟩ := v.identity.mp bad
    exact TwoActual.noSort.mp l.supplied (reflectTrial r l.underOld x (f l.underOld))
theorem universalAtSupply :
    (∀ (I : Type u) (Q : Spec I), EP Q) ↔ TestOneSupply system none :=
  criterionAtSupply rules universal systemEP
theorem starAtSupply : EP Delay.P ↔ TestOneSupply Delay.P () :=
  criterionAtSupply starRules single id
#print axioms universalAtSupply
#print axioms starAtSupply
end FrontierResearch.FixedPredicate
```

## Sixth test. A normal predicate for the full problem

One can keep the varying part normal by allowing the original local suffix. First consider an open form of [C107](../research/claims/C107.md). Use the same two table conventions as in test five. Put

    H = ΠX:e.(X → e) → X → e
    r′ = λX:e.λF:(X → e).λy:X.F (I(X) y)
    r  = λX:e.λF:(X → e).λy:X.F y .

Both have R type H. Fix any lower bound ℓ. In any R-valid Γ of length greater than ℓ take **normal** p of R type H → e with

    p r′ ↠ e → D       Γ ⊢R D:s
    p r  ⇝ e → M .                                                   (8)

Here ⇝ stops at the first weak-head product. The first path is unrestricted. Must M have a reduct with **any** R sort in Γ?

**Answer relative to EP.** This test is equivalent to historical EP, even with exactly two occurrences of the bound z of p = λz:H.b₀. Moreover a failure can have a **normal form** for M and D ↠ M. With at most one occurrence the answer is always yes. The closed normal test in C107 is equivalent to [Six](../research/claims/C103.md). No equivalence of Six with EP is assumed.

EP suffices by ordinary subject reduction on the second path, formation inversion and instantiation with e. For necessity take a [Seven failure](../research/claims/C089.md) with the prescribed lower bound. Thus

    Z ⊢R E:e       E = k (λd:e.g e)         Eσ = E

for a normal telescope Z and the two-block supply σ into Γ. E is normal with **no R typing** in Γ. The notation identifies the two local variables across the change. Add a last variable u:ΠX:e.X to the target. Put

    L = ΠZ.e          b = λZ.E         Y = ΠZ.E
    A = b σ           a = u Y σ
    T = Πf:L.Πw:f σ.e
    P(V,v) = Πj:((e → V) → e). j (λd:e.v) .

L,b,Y are closed and normal. They have R assignments e,L,e respectively by formation and introduction. The open a,T are normal. The open A has R sort e and reduces to E. Every application of a telescope uses domain joins without reducing the actuals or the remaining codomain. Thus a has R assignment **E**, and every R assignment of a reduces from E. Start with u, whose type is normal, then use the literal product Y, and invert through σ with assignment reductions. The same bound applies after weakening. Consequently no reduct of

    M = P(A,a)

has **any** R typing. Its normal argument λd:e.a would have to have one, forcing an R-sorted assignment below E. Drop the unused declarations by [strengthening](../formal/FrontierResearch/Thin.lean#L118), keeping E since it is normal. This contradicts the original failure. On the other hand

    D = P(A,I(A) a)

has R sort e. As in test five the identity call can take exactly A. Moreover D ↠ M ↠ P(E,a), and the last term is normal.

Keep the application giving A unperformed inside the normal predicate. Use

    p = λz:H.z T (λv:T.v b a)
                 (λf:L.λw:f σ.z (f σ) (λx:f σ.e → P(f σ,x)) w) .

In the last argument f σ has R sort e, so the call at z gives e, and this argument has type T. In the first lambda v b takes the product with domain A. The assignment E of a suffices there, by reducing the domain. Thus p has R type H → e. All applications in its syntax have variable heads, including within the annotations, b, a and the actuals. In particular b never occurs as an operator in p. There are just two z's.

With r, weak-head evaluation gives the last argument with f,w supplied by b,a. The inner call then reaches e → P(A,a), **without entering A or a**. With r′ contract the first inserted identity, and at the inner call leave I(A) a intact. This gives e → D. These are exactly (8). The outer use at T has a normal first argument even with all the local variables free. The inner call at f σ is where a choice about a future f is needed. The construction uses an open variable to obtain an assignment with no R sorting. It differs from [C116](../research/claims/C116.md), where only the ordinary operator is tested and reaching an unsorted **endpoint** by head steps is enough.

### One use

The argument of [C108](../research/claims/C108.md) extends to open normal predicates, with the target variables fixed. Here are the details using (2) instead of a walk. A neutral p cannot give the second product. Thus by normality and typing it must be λz:H.b₀. The product and sort forms cannot have a product assignment. If b₀ is a product, b₀[r/z] is R-sorted by exact substitution, so invert it and remove the dummy binder. In the other possible case b₀ has head z in an application. A bare z only gives a lambda and a different neutral head stays neutral.

If there is at most one use, counting annotations, then b₀ = z V v₁ … vₙ with V and all vᵢ independent of z. V is normal and has only fixed free names. In b₀[r′/z] contract the first binder of r′ with annotation e, then the identity under the remaining lambdas with annotation V. Both steps are allowed by c. The result is reached from b₀[r/z] as well. By head factorization the delayed instance reduces to e → D. Project the two steps across this reduction by (2). This gives a c reduct of e → D reachable from p r. Take a sufficiently late J iterate from test one, still reachable from p r and sorted by R at e, using the mixed rule to start at e → D. By head factorization this product reduces from e → M. Inversion and instantiation with e give a sorted reduct of M. There is no restriction on the heights of the proofs in Γ.

## Seventh test. A fixed contraction with normal surrounding syntax

In fact the construction is pointwise. Take **any** input to [C089 test 1](../research/claims/C089.md#tests), with E:e normal in Z and normal actuals σ in arbitrary R-valid Γ. No splitting is needed. Write Q = Eσ, which can have no normal form. Extend Γ by the same u, and keep all the definitions in test six, replacing the assignment E of a by Q. Everything up to (8) works, with the following equivalence in place of the negative conclusion.

    Q has a reduct with an R sort in Γ
       iff    M has an R typing
       iff    some reduct of M has an R typing .                     (9)

Here and below the extra u in the right-hand tests can be retained. If Q reduces to an R-sorted V, type a at V and λd:e.a at e → V. The domain of j in M can be reduced accordingly since A ↠ Q. This gives M:e by R. Conversely in any typing of a reduct, invert the application and lambda to sort an assignment below the weakened Q. An extra declaration does not occur in Q. Use Thin.drop at each such declaration with the **reduction from the weakening of Q**, lowering its witness as well. This works even if V itself is unknown or large. The delayed D has sort e and reaches M by one identity step.

Now use these *different* fixed declarations from C107.

    J₁′ = Πp:(H → e).p r′               J₁ = Πp:(H → e).p r
    D₁ = J₁ → J₁′                       i₁ = I(J₁)
    K = Πf:L.Πw:f σ.((e → P(f σ,w)) → e)
    C(x) = Πl:K. l b a (λd:e.x p e) .

The p in C is exactly the predicate of test six. K has R sort e already under Γ. C(x) is **normal** with just one x. Under x:J₁′ the assignment of x p can reduce to e → D. Thus x p e takes D and λd:e.x p e takes e → D. Reduce the latter assignment to e → M to match the domain of l b a. This is legal without sorting M. We obtain C(x):e by R.

Under x:J₁ a typing of C(x) forces a typing of λd:e.x p e. Every assignment of its body reduces from M by variable inversion, head factorization through the second path of (8), and the last application. Thus M has an R-sorted reduct by inversion at the lambda and strengthening. Conversely if (9) holds, M:e itself works as the body assignment, giving C(x):e in this context. Consequently

    Γ,u ⊢R Πx:J₁′.C(x) : e
                   ↓ one fixed identity contraction
    Γ,u ⊢R Πx:J₁.C(x) : e          iff (9).                          (10)

The first product has **one redex in total**, at an identity on a bound variable with a single variable as annotation and another as operand. The new product is normal. Even typing it at any assignment suffices for (9). We can close u by a product in both lines of (10). This extra normal declaration is the same constant for every telescope.

### An actual supply

Write C(v) for capture-free insertion in the enlarged scope and put

    B(y) = Πu:(ΠX:e.X).Πx:J₁.C(y x) .

In Γ,y:D₁ this is normal of R sort e. Indeed y x now has assignment J₁′, so the previous proof works. The supplied term i₁ has normal R assignment J₁ → J₁. There is again a pointwise equivalence

    (9)    iff    some reduct of B(i₁) has an R typing in Γ .         (11)

For sufficiency of (9) contract the sole identity redex. Conversely invert the two fixed products in any proposed typing. Both x and I(J₁) x can receive only J₁ by application and introduction inversion and normality. The preceding bound by M applies in either case. This proves (11).

Thus the two tests (10) and (11), universally over these inputs, are each equivalent to historical EP in the indicated systems. They can be restricted to the Seven instances in test six for the full problem. With Γ **empty**, already the general pointwise construction on closed supplies tests exactly Six. Moreover for that last equivalence we can replace the constructed B(y) by **any normal** R-sorted body at e in y:D₁. Indeed under Six move to y:J₁ → J₁ by ordinary conversion, recover by [C103](../research/claims/C103.md) in this normal context and substitute i₁ exactly. Similarly Six suffices for arbitrary normal C at e under the old declaration in the product test. In the other direction no arbitrary-body assumption is needed.

### Back to the comparison

The ordinary proof of (7) works over an arbitrary R-valid prefix for A,a closed and C allowed to use the prefix. Strengthening drops only h in the converse, since C[a/x] is independent of it. Take A = D₁, a = i₁, C = B. As in test five, the **only** failed check in that tree is the single variable annotation X whose actual D₁ has one redex under binders, with normal endpoint J₁ → J₁. Now even the varying B is normal. Allowing that comparison for these inputs with a conclusion of any recovery suffices for the corresponding historical EP. For the closed inputs it suffices for Six. Conversely the positive answers give the exact trial typing by (7) and (11). The stdin check above concerns the closed general trial, not the open extension or the constructions in tests six and seven.

## Eighth test. Two closed normal functions at the head display

One can separate producing the requested type from producing the operand. Use

    H₀ = ΠX:e.X → X        i₀ = λX:e.λx:X.x
    G = H₀ → e              J₂ = Πv:G.v i₀ .

Take any two **closed normal** v,w with R type G such that

    v i₀ ⇝ Πr:e.N              Q = N[e/r]              w i₀ ≡ Q .     (12)

Add just g:J₂. Now make the following replacements throughout tests six and seven, including inside p,T,K.

    u:ΠX:e.X   becomes   g:J₂             L becomes G
    b becomes w         σ becomes the single argument i₀
    A becomes w i₀      a becomes g v e .

There is no Y in this version. All the surrounding syntax in p and C is fixed. In particular **T and K are fixed closed normal types**. The call v i₀ has R sort e by exact application. By reduction of its assignment g v can take the first product in (12), so a has R assignment Q. Every assignment of a reduces from Q by first-product factorization. This replaces the earlier inversion through σ. For the positive directions use the join between w i₀ and the assignment of a. For example, given a sorted V below Q, take a join V′ with w i₀, type λd:e.a at e → V, and reduce this assignment and the domain of j to e → V′. There is no need to sort V′.

The same proofs now give the paths and sorting in (8) in the one-variable context g:J₂ and the equivalences (9)–(11) at this Q, with g in place of u and empty Γ. The arbitrary length condition of test six is separate. This includes the single exceptional comparison in the trial. The result depends on v but is **independent of which w** realizes the comparison. Even the requirement w i₀ ↠ Q can be imposed when testing Six. Indeed Six suffices by [the first-product test](2026-12-15-before-the-return-product.md#eighth-test-one-fixed-declaration-and-no-assumption-of-six). Conversely given a closed specialization Eσ, use

    L₀ = ΠZ.e
    v = λp:H₀.p L₀ (λZ.Πr:e.E) σ
    w = λp:H₀.p L₀ (λZ.E) σ .

Both have the required R typing by the domain joins. The first head path stops with Q = Eσ and the second reaches it. This also works at the empty telescope. The two functions may share the entire supply.

### If the two branches never escape

Use ★. An [ordinary persistent input](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation) in any specification gives, by [the construction at the first product](2026-12-15-before-the-return-product.md#produce-f-from-p-directly), v as in (12) such that **every** reduct of Q lacks **any** R typing in **any** context. That construction does not assert that its translated term still has the literal display. It uses the stronger bound on the untypability of the actual codomain after all substitutions. The closed Q has ordinary sort ★ by ordinary subject reduction, formation inversion and substitution. By [unconditional representation](2026-12-15-normal-inputs-for-head-observations.md#third-test-an-unconditional-representation) write Eσ ↠ Q for normal E of R sort ★ under a normal telescope at a closed normal supply. The w formula above then gives w i₀ ↠ Q. It makes no assumption that Eσ itself is lost.

At this v **every** choice of w in (12) forces the failure in (10), now a closed product after binding g. Also

    w i₀ ≤ Q    is impossible,                                       (13)

even with extra fixed names. Indeed w i₀ is R-sorted and a late enough J iterate would sort a reduct of Q. The same exclusion holds with any other R-sorted representative on the left in any R-valid context. In particular the failure of (5) at the inner call in the predicate cannot be remedied by picking a different such w with a c path to a normal type. That normal type would be reachable from Q by confluence. This is an exclusion on *all choices of witness to the conversion*, conditional on the infinite two-branch hypothesis.

### Status and pivot

Independent review checked the directions of the two comparisons, the one-use argument, the pointwise inversions and the choice of w. The closed trial ran on Lean 4.33.1 from the block above, reporting propext and Quot.sound, with Classical.choice also in the two equivalences. The implication from an infinite display uses the cited ordinary constructions. There is no converse here. No witness v with these losses has been obtained. The [paired binders](2026-12-14-head-test-limit.md) still prohibit taking the display as a necessary subterm of each failed judgment. The sharpness examples above explain why imposing normal syntax everywhere except at the comparison does not finish the problem. The root of (10) is already a product with a unique reducible site, and the general test needs arbitrary original local declarations outside it.

**Historical EP, Six and the existence of the display are open.** The [printed rule](../research/claims/C001.md) is separately refuted. Pivot from classifying the sites of comparisons to studying the first product in (12). Can one use the actual R derivation of the normal v to produce an R sorting below Q without requiring the comparison with an independently chosen w?
