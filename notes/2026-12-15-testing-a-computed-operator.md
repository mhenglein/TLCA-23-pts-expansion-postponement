# Testing a computed operator

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7746517157) · [Problem](../research/problem.md)

**Historical EP and the two-branch test remain open.** [The application calculation](#third-test-a-computed-operator-under-a-dependent-application) includes arbitrary dependent codomains when the conversions satisfy comparisons at finite indices. A bad head step [forces a failure at a bounded index](#fourth-test-what-about-a-redex-created-during-head-evaluation). Conversely the existence of any infinite marked path is equivalent to failure of the level-three check at [one fixed normal term and type](#eighth-test-the-probes-themselves-can-pass-at-every-level) with an axiom-free Lean check of their reduction-only typing. The probes witnessing that conditional failure pass at every index.

## Route before investigation

The [endpoint lemma](2026-12-15-typing-a-contraction-before-using-it.md#endpoint-lemma) uses three conditions on a substitution. Try testing also the assignments of lambdas obtained by evaluating a function. Require the tests only when a given computation terminates, and pay for recursive tests on the argument with the step that actually supplies it. Determine whether this proves the needed exclusion for folded operators taking an identity, with no limit on the number of arguments or the local context. Check product projection, beta, application congruence, and examples where expansion creates a mark. Compare [C033](../research/claims/C033.md), [bounds under substitution](2026-12-15-bounds-under-substitution.md), [the paired binders](2026-12-14-head-test-limit.md) and [C089](../research/claims/C089.md). Pivot after at most eight unsuccessful attempts. Work first in ★.

## Notation

Use the [typed equality rules](2026-12-15-typing-a-contraction-before-using-it.md#first-test-a-typed-equality-premise), e:e, ordinary typing, and deterministic weak-head steps counted one contraction at a time. Write I(Y) for λv:Y.v. The [marks](2026-12-15-typing-a-contraction-before-using-it.md#second-test-select-the-identity-application-while-it-is-still-open) at b I(Y) require that after every ordinary substitution every lambda reduct of b has a written domain beginning with two products. HasW means one can follow an infinite succession of head paths to products, selecting such a marked contraction on each and restarting in its actual identity annotation. We observe this property [at arbitrary words](2026-12-15-typing-a-contraction-before-using-it.md#seventh-test-read-a-comparison-under-the-predicate-variable). Before each instruction evaluate to weak head. Select a product domain or codomain (d or c), a lambda domain or body, or the jth operand at a variable head. Retain the binder in a body or codomain. Failure to expose the requested field gives no. As in the [word test](2026-12-15-typing-a-contraction-before-using-it.md#fourth-test-one-or-many-enclosing-products), pick maximal eligible marks on the starting expression and transport them through these instructions. At the end test the infinite path with those marks. In particular the empty word tests HasW. Each new comparison of two raw expressions, including each position in the definition of E below, starts its own word tests with maximal eligible marks there. These answers are invariant under unused extension and under ordinary conversion of the context. We will keep the scope and its declarations explicit when actual variables are supplied.

## First test. Why just demanding more of the operator seems circular

Suppose a function f has assignment A and evaluates to λx:T.b. If A evaluates to Πx:D.B, we want that D and T give the same answers. We would also like to use the same test on b[a/x] at B[a/x]. What to require of a? If the answer is the very same test at D, the proposed definition uses itself negatively with no bound on the depth of the request. The [two argument classes](../research/claims/C033.md) address this difficulty in the EP problem. We will use a decreasing number for the present question instead.

There is a second problem even at a fixed instance. On converting A to another assignment whose first product is Πx:D′.B′ we need the test on the returned term at B′[a/x]. Agreement of B and B′ under a fresh variable is insufficient. They must be compared **after** supplying a. Avoid inserting a into a proof which was supposed to be smaller.

## Second test. A family of checks on ordinary terms in a fixed context

All contexts below are ordinary contexts. An extension appends finitely many well-formed declarations, possibly none. Write Eₙ(A,A′) for a comparison of ordinarily sorted expressions and Cₙ(m,A) for checks on an ordinary typing m:A. Require ordinary convertibility for E and ordinary typing for C. All clauses below must hold in the given context and after **every extension**, weakening the expressions. Define first E₀ then C₀, then E₁ and C₁ and so on.

### Comparison Eₙ

Compare at each position reached by zero or more d instructions. Use only positions reached on both sides. Convertibility ensures that the same positions are reached, and corresponding expressions are convertible by confluence and head factorization. At each such position U,U′ require the following.

1. All word answers agree.
2. If the two head products are Πx:D.B and Πx:D′.B′, for each j < n and each a satisfying Cⱼ(a,D) **or** Cⱼ(a,D′), require Eⱼ(B[a/x],B′[a/x]).

Only d is iterated in setting up clause 2. In particular the test at a whole product under the uninstantiated c in clause 1 uses just ordinary word answers there. The second clause descends in n even for arguments that are variables. It compares **the same** a at the two returns.

### Term check Cₙ

If m is a literal variable, require Eₙ between A and its declaration. For each evaluation of m to a first lambda λx:T.b in k ≤ n steps, write Πx:D.B for the first head product of A. Such a product exists by ordinary subject reduction and generation. Under ordinary conversion D and T agree and b:B under x:T. Require

1. Eₙ₋ₖ(T,D),
2. if b is the bound variable x, that the answer on A at c followed by any word be that of T at that word,
3. for j < n−k and Cⱼ(a,T), that Cⱼ(b[a/x],B[a/x]).

There is no demand for an evaluation to terminate. In the identity check compare words, without the second clause of E. In particular C₀ includes the three literal endpoint checks from the [previous note](2026-12-15-typing-a-contraction-before-using-it.md#which-substitutions-to-allow). We ask for actual lambda exposure in all finite times up to n. We make no demand for a proof of the typing of an unevaluated body to be smaller than any proof given initially.

### Elementary properties

These conditions are stable under extension by their quantifiers. They are downward closed in n. Indeed E just tests fewer j, and C uses this fact with fewer observations and arguments. Eₙ is an equivalence on each conversion class. In addition,

* at the first head products Eₙ implies Eₙ(D,D′),
* Cₙ(m,A) transfers to Cₙ(m,A′) under Eₙ(A,A′).

For the proof use induction in increasing n. The domain assertion follows by dropping the initial d in the list of positions. For transitivity of E, use three head products at any such position. An argument admitted at one outside domain passes at the middle domain too, by projection to that domain and transfer at j < n. Use both return comparisons and transitivity at j. Symmetry and reflexivity are immediate using the corresponding earlier levels. For transfer at n use transitivity on the variable and lambda domains, agreement of word answers on the assignment for the identity check, and the return comparisons at j followed by transfer at j. The argument passes at D by clause 1 of C and transfer at j. This order avoids an appeal to transfer at n while establishing transitivity at n.

## Third test. A computed operator under a dependent application

An ordinary substitution passes at n if each image passes Cₙ at its specialized declaration. Include the empty substitution and identity substitutions. We can lift under a fresh binder or extend by an actual passing term using the stated extension property and reflexivity of E. Take any finite ordinary typing derivation. Use the following condition on **each conversion rule in that derivation**, in its local scope.

> For every n and every substitution passing at n, the two assignments of the conversion after this substitution satisfy Eₙ.

Then every conclusion m:A passes Cₙ after every substitution passing at n. The argument is induction on the typing proof with all n available. For sort and product there are no term conditions. Use lookup and restriction at variables and weakenings. Use the transfer result at conversion. The same proof works for the typing rules of the judgmental presentation, considering the equality premise of a typing conversion as the comparison it requires.

At a lambda with body b:B lift the substitution by a fresh variable. The domain condition is reflexive. If the actual body becomes that variable, the variable clause at the body gives Eₙ between its assignment and the binder domain. This gives all the required word answers after c. For each j < n extend the substitution instead by the indicated passing argument at index j, using downward closure on the original images. The induction hypothesis on the body at j gives the actual returned check, with exactly B specialized at that argument.

At application f a, write the specialized function assignment as Πx:D.B. Assume f a reaches a lambda in h ≤ n steps. Necessarily f reaches λx:T.b in some k < h steps, one step supplies a, and b[a/x] reaches that lambda in h−k−1 steps. Put

    j = n−k−1 .

The argument passes at j at D by induction and downward closure. The function check compares T with D at n−k. Transfer the argument to T at j. The returned check gives Cⱼ(b[a/x],B[a/x]). Its remaining allowance at the final lambda is exactly

    j−(h−k−1) = n−h .

All three lambda clauses for f a follow, including the next actual argument clause. A literal variable cannot be the application f a. Since the same calculation works in every target extension, this proves the assertion.

In particular at **any** application in the derivation and under such a substitution it is impossible for f to expose in ≤ n steps a lambda whose domain begins with two literal products, while a is I(Y) with HasW(Y). The function comparison forces a negative answer at c of D. The identity check forces a positive answer. There is no independence restriction on B and no bound on the number of declarations used in either proof.

## Fourth test. What about a redex created during head evaluation?

The preceding conclusion observes the application at a node of the proof. Even the very first application consumed may be one created by a preceding step. There is a simultaneous strengthening.

Call a head contraction bad if its operator domain literally begins with two products and its operand is I(Y) with HasW(Y), in their current ordinary scope. Extra operands are allowed. In every Cₙ check also require

> None of the first n weak-head contractions of m is bad, stopping earlier if the path ends.

Use this version **everywhere**, including in E at the smaller indices. We continue to write E and C for the resulting tests. The elementary properties still hold. The new clause is independent of the assignment and monotone with respect to shortening the path. The computation itself and the HasW test are invariant under weakening. For test three the only additional case is an application. While the operator takes steps the new clause follows from the operator proof, since the trailing operand changes none of those redexes. If the operator reaches a lambda with k < n steps spent, the next contraction is safe by the last paragraph of test three. After it the new clause follows for the remaining j = n−k−1 steps from Cⱼ of the substituted body. This does not require the application ever to return a value. It proves the strengthening.

**Consequently**, if t admits HasW, take any ordinary proof of t:e. Take h to include the first selected step in one witnessing path. Some conversion in that proof fails the condition from test three **at an index n ≤ h**, using the strengthened checks also for the substitutions. Otherwise the proof of test three restricted to levels through h gives the new clause at the identity substitution with index h. At the selected step the restarted annotation has HasW and the written domain begins with two products. This contradicts the clause. The same conclusion applies to a typing of any t with such a bad head step whether or not t itself reaches a product.

At a failed Eₙ comparison between convertible assignments one can follow d instructions and the second clause of E until reaching differing word answers. Each use of the second clause passes a specific actual argument, qualified at a strictly smaller index than before. All resulting expressions are ordinarily sorted. In particular this reduction to differing answers is finite. It is not legitimate to treat the final arguments as being qualified at the original n.

This is also an exact existential test for HasW in ★. A failed Eₙ at a typing conversion under a passing substitution gives an ordinarily sorted expression with HasW. In fact the terminal difference of word answers gives a positive observation. Its final expression has an ordinary typing, by generation along all field and variable-argument choices. It has ordinary sort e since it reaches a product. Use subject reduction, generation at the product, uniqueness of ordinary types up to conversion in ★, and ordinary conversion to e. Thus the implication also holds if extra variable and lambda instructions are retained. The witness may be in an extended context and need not be either original side of the comparison. No property of a specific fixed operator follows in this converse.

## Fifth test. The order of the quantifiers

Fix any ordinary Y:e with HasW. Necessarily Y is not a literal product. Write P for a product reduct, V = Y → Y, and J = Y → P. In particular J begins with two products and V does not. In the same context put

    q₀ = λu:J.(e → e)         F = V → e
    qᵢ₊₁ = I(F) qᵢ .

Each qᵢ has ordinary type F, using conversion. The following single open beta comparison can be typed **without using Y**.

    z:e, q:(z → z) → e
    (λx:(z → z).q x) I(z)   =   q I(z)    : e .

For each n send z to Y and q to qₙ₊₁. If the head path of Y contains a bad step within n, then **this substitution does not pass** with the strengthened clause of test four. Supplying Y freely as a hidden input is therefore not a countertest to that clause. One can first use the original checks of test three. There Y passes at every level at e since it is neither a variable nor a lambda and cannot reach a lambda. The delayed function passes at n, as it does not expose its lambda within n steps. The right expression has HasW because qₙ₊₁ has only lambda reducts with two products in their domains, also after substitution. Thus the application can be marked, with Y available for the restart. On the left the root application cannot be marked. The domain is V itself. In the body the operand is x, not an identity. During the ensuing head computation no marked steps inside Y are used. None of the delay steps can be selected, since their operators' domains are F, which does not start with two products. Hence the comparison fails Eₙ in the original version, for every n with an appropriate substitution. This removes the hope of lifting the unstrengthened bounded condition by merely choosing n large compared with the original proof.

For the strengthened version there is a repair of the countertest. At n replace Y by

    Y₀ = Y           Yᵢ₊₁ = I(e) Yᵢ
    Z = Yₙ₊₁ .

Recalculate V,J,F and qᵢ with Z and the **same** P. The inner computation of Y is reached without consuming a selected step. Marks in Y can be retained unchanged so Z has HasW. Both Z and the new qₙ₊₁ pass the strengthened checks at n. Their first n steps use operators with domains e and F respectively. Neither has reached its first value. The previous difference of answers persists for the new substitution. It is the very **same** open comparison for every n. Its typed proof needs only the beta rule and typing rules with no conversions.

## Sixth test. Closing the comparison

One might still demand a single substitution good at **all** levels, hoping to get the unbounded property of test four. We can dispense with the substitution altogether.

    L = Πz:e.Πq:((z → z) → e).(λx:(z → z).q x) I(z)
    R = Πz:e.Πq:((z → z) → e).q I(z) .

These are closed and ordinarily sorted by e, both by proofs using no conversions. They differ by just one contraction. Their typed equation uses the same beta and product congruences (with ordinary reflexive comparisons of the domains). Yet

> There is an ordinary Y:e with HasW in some ordinary context if and only if E₂(L,R) fails in the empty context.

For the forward implication use the universal extension clause to work in the context of Y. In test five use Z = Y₂, which passes at 1. Compare returns at j = 1 supplying Z. Compare the next returns at j = 0 supplying q₁ with the new V,J,F. At 0 it passes since it is an application. At the two final expressions the empty word gives different answers. Use the actual head steps of test five with those shorter delays. The reverse implication is the positive-observation argument of test four. This includes a failure under **any** one of the extensions in the definition of E and on **any** word.

In fact E₁(L,R) holds regardless of HasW. To see this, compare L,R before supplying any argument, or after giving just z an arbitrary ordinary image with q still fresh. The displayed innermost expressions then have the same variable head q with the same operand I(z), using the chosen z in the second case. Neither reaches a product, so neither has HasW. All nonempty words agree too. The product domains above these expressions coincide. An E₁ comparison can supply at most the outer z this way, or descend d to identical expressions. Its first clause uses only fresh binders. This proves the assertion. In particular the small index here controls **when** an arbitrary probe of the open operator can first be made. It does not control how long the resulting probe can take.

There is even a fixed ordinary conversion rule occurrence to which this applies. In the context l:L convert the assignment of l from L to R. The proof needs just this one ordinary conversion. For its image take l itself in the same context, passing at all levels. The target can be further extended by the context of Y weakened past l. Thus requiring all-level substitutions at this particular rule does not repair the discrepancy. A computation that simply returns l is safe at every head step.

## Seventh test. A closed normal term at its normal reduction-only type

In ★ use these expressions under z:e, writing arrows to the right.

    D = z → z         F = D → e         G = D → D
    K = Πg:G.Πq:F.q (g I(z)) → e

    m = λz:e.λk:K.k I(D)
    A = Πz:e.Πk:K.Πq:F.q (I(D) I(z)) → e
    B = Πz:e.Πk:K.Πq:F.q I(z) → e .

Here m and B are closed normal expressions. There is a proof of m:A without conversions. Indeed I(D):G and the instantiation of the type of k gives exactly the last product of A. For formation of that assignment one uses I(z):D and q:F, again with no conversions. **One** compatible step reduces A to B, so m:B already holds in R. In particular the ordinary proof using that conversion is no challenge for historical EP. Nevertheless

> Some ordinary Y:e has HasW if and only if C₄(m,B) fails.

**From failure.** In the absence of any such Y all Eₙ comparisons hold between convertible ordinarily sorted expressions. Indeed the first clause agrees because all answers are negative, and the second follows by induction at smaller indices. Apply tests three and four to the indicated proof with its one conversion, using the empty substitution. This gives C₄.

**From Y.** Work in its context as an extension. Use Z = Y₄ as in test five, and specialize D,F,G,K at Z. The following are the actual probes of C₄.

1. Supply Z at j = 3. It passes at e with no bad step among the first three.
2. At λk supply at j = 2

       k₀ = λg:G.λq:F.λv:q (g I(Z)).e .

   This passes C₂ at K. In fact the version with z variable has a typing at K with no conversions, so test three with the strengthened checks and the image Z at 2 applies. This probe uses no unrelated conversion of the declared type of k.
3. The resulting term k₀ I(D) must pass at 2. Its single step exposes a lambda with domain F and body λv:q (I(D) I(Z)).e. The first head product of the requested assignment is Πq:F.q I(Z) → e. At the lambda clause take j = 0 and supply the delayed q₁ of test six for Z. More explicitly put J = Z → P and supply I(F) (λu:J.(e → e)), where P is a product reduct of Y. This is ordinary at F and passes at 0.

The required C₀ now compares the following domains by E₀, writing r for that last probe.

    r (I(D) I(Z))            r I(Z) .

On the right the application can be marked, and the path restarts in Z. On the left the same operator reaches the ignoring lambda, with its argument still an application. Its only preceding contraction used domain F. Neither step on the left can be selected. Thus these domains differ at the empty word, contradicting C₀. This proves the equivalence.

This last test uses only the comparison at a computed **lambda domain** and the empty word. It does not rely on detecting a mismatch by the clause for a variable or by the extra identity check on the returned lambda. That lambda ignores its input and returns e.

## Eighth test. The probes themselves can pass at every level

The delays in test seven give up the checks on the actual probes beyond the indicated finite levels. There is another closed normal example which removes this feature. Put

    D(z) = z → z                   F(z) = D(z) → e
    N = Πz:e.D(z)                 H = Πz:e.Πq:F(z).e
    i = λz:e.I(z)
    L(g) = λz:e.λq:F(z).Πw:q (g z).e          for g:N
    R    = λz:e.λq:F(z).Πw:q I(z).e
    K = Πg:N.Πr:(H → e).r L(g) → e .

All displayed expressions are normal in their given variable scopes. Both L(g) and R have type H by the common rules with g:N when needed. Now set

    m = λk:K.k i
    A = Πk:K.Πr:(H → e).r L(i) → e
    B = Πk:K.Πr:(H → e).r R → e .

Again m and B are closed normal. The common rules give m:A. A single compatible contraction of i z gives B. In particular m:B holds in R.

**Claim.** Some ordinarily sorted Y admits HasW if and only if C₃(m,B) fails. Given Y the failure uses two actual probes that each pass all the strengthened checks at their own types at **every finite index**. They are independent of the choice of the index.

Absence of Y again suffices for success by tests three and four. For a witness to failure, work in the context of Y and choose a product reduct P. Use

    Q = λu:(Y → P).(e → e)
    r₀ = λa:H.Πt:a Y Q.e
    k₀ = λg:N.λr:(H → e).λv:r L(g).e .

First check the probes.

* k₀ has type K by the common rules alone and passes at every level by tests three and four.
* Q has ordinary assignment F(Y) by conversion. Thus a Y Q:e in the indicated scope, and r₀ has ordinary assignment H → e. It passes at every level. Indeed its domain agrees by reflexivity, it is no identity, and after giving it **any** passing a the resulting product at e is an immediate head value. The definition of C makes no demands on the fields of this product. This verification works in arbitrary extensions. It uses only ordinary typing inside the product.

Now supply k₀ at level 2 to m in the proposed C₃ check. One step of k₀ i gives the lambda with binder r:H → e. Supply r₀ at level 0. The resulting lambda would need

    E₀(r₀ L(i), r₀ R) .

At the first d position this compares L(i) Y Q with R Y Q. At the second d position it compares

    Q (i Y)             Q I(Y) .

The former has no HasW since its one ignoring step has an application for operand. The latter has HasW by a marked step with restart at Y. This is a difference at the **empty** word at this position. The d positions in E each start a comparison on the expressions found there. The proof would be invalid for a single two-letter word test with marks chosen only at the start of r₀ L(i) and r₀ R. The separate comparisons at d positions are what give domain projection at unchanged index in test two.

Only m:B above is the reduction-only assertion needed here. The probes are required to be ordinarily typed. One can also examine the actual ordinary term m k₀ r₀. Its three head steps give λv:r₀ L(i).e. The difference of domains survives without reference to the bookkeeping of indices. Both probes passed everywhere despite the calculation in the product field. In particular strengthening the time allowance at supplied arguments alone cannot make this domain condition necessary for reduction-only typing if HasW is possible.

## Kernel check for the eighth test

Lean 4.33.1 accepted the input below with `lake env lean --stdin` in `formal/`. The two axiom reports are empty. This checks the normality of m and B, the proof of m:A by the common rules, and the proof of m:B in R. The [definitions of the rules](../formal/FrontierResearch/Rules.lean) use newest-first contexts and de Bruijn indices. `Delay.P` has one sort with its axiom and rule. `J` takes a valid R context as input. `L` weakens its first argument across the two binders. In `out`, a is already in scope of r. In `cut` there is a single use of beta. The arguments concerning indices, infinite paths and probes are informal.

```lean
import FrontierResearch.Delay
import FrontierResearch.ExtraArgument.Fixed.Normal
namespace FrontierResearch.Computed
open Tm Regular
open Delay (P)
open ExtraArgument.Fixed (NF)
abbrev T := Tm Unit
def e : T := sort ()
def D (n : Nat) : T := pi (var n) (var (n+1))
def F := pi (D 0) e
def N := pi e (D 0)
def H := pi e (pi F e)
def i := lam e (lam (var 0) (var 0))
def L (g : T) := lam e (lam F (pi (app (var 0) (app (g.ren (·+2)) (var 1))) e))
def right := lam e (lam F (pi (app (var 0) (lam (var 1) (var 0))) e))
def out (a : T) := pi (pi H e) (pi (app (var 0) a) e)
def K := pi N (out (L (var 1)))
def subj := lam K (app (var 0) i)
def A := pi K (out (L i))
def B := pi K (out right)

variable {Γ : List T} {a b X Y : T}
def J (Γ : List T) (a X : T) := Valid P .only Γ → R P Γ a X
theorem u : J Γ e e := fun v => v.sorts trivial
theorem v {n} (h : Lookup Γ n X) : J Γ (var n) X := fun w => w.vars h
theorem p (x : J Γ X e) (y : J (X::Γ) Y e) : J Γ (pi X Y) e :=
  fun w => .prod (x w) (y (w.extend (x w))) trivial
theorem l (x : J Γ X e) (y : J (X::Γ) Y e) (d : J (X::Γ) b Y) :
    J Γ (lam X b) (pi X Y) :=
  fun w => .abs (d (w.extend (x w))) (p x y w)
theorem ap (f : J Γ b (pi X Y)) (g : J Γ a X) : J Γ (app b a) (Y.inst a) :=
  fun w => .app (f w) (g w)

theorem nn : J Γ N e := p u (p (v .zero) (v (.succ .zero)))
theorem ii : J Γ i N := l u (p (v .zero) (v (.succ .zero))) (l (v .zero) (v (.succ .zero)) (v .zero))
theorem ff : J (e::Γ) F e := p (p (v .zero) (v (.succ .zero))) u
theorem hh : J Γ H e := p u (p ff u)

theorem left {g} (x : J (F::e::Γ) (g.ren (·+2)) N) : J Γ (L g) H := by
  exact l u (p ff u) (l ff u (p
    (ap (Y := e) (X := D 1) (v .zero)
      (ap (X := e) (Y := D 0) x (v (.succ .zero)))) u))
theorem output {a} (d : J (pi H e::Γ) a H) : J Γ (out a) e :=
  p (p hh u) (p (ap (X := H) (Y := e) (v .zero) d) u)
theorem kk : J Γ K e :=
  p nn (output (left (v (.succ (.succ (.succ .zero))))))
theorem source : R P [] subj A := by
  have h : J [] subj A := l kk (output (left ii))
    (ap (X := N) (Y := out (L (var 1))) (v .zero) ii)
  exact h (valid (Has.ax (P := P) (k := .only) (s := ()) (t := ()) trivial))

theorem cut : Red A B :=
  .pi .refl (.pi .refl (.pi (.app .refl
    (.lam .refl (.lam .refl (.pi (.app .refl .beta) .refl)))) .refl))
theorem target : R P [] subj B := .reduce rfl source cut
theorem normal : NF subj ∧ NF B := by
  unfold subj B K out right i N F D H L e
  simp only [ren]
  constructor <;> repeat' first | apply NF.var | apply NF.sort | apply NF.pi | apply NF.lam | apply NF.app | (intro _ _ h; cases h)
#print axioms target
#print axioms normal
end FrontierResearch.Computed
```

## Review and next question

Independent review covered the index induction, proof of transfer, application accounting, the two delays, both normal examples and the role of separate domain observations. The calculation for the actual probes in test eight reuses no computational assumption on Y beyond its given infinite property. In particular this is **conditional** on an ordinarily sorted marked path. The argument does not produce such a path.

The [fixed-operator implication](2026-12-15-typing-a-contraction-before-using-it.md#third-test-every-order-must-use-a-new-identity) still works in the forward direction. A successful operand forces the level-three failure above. The converse here gives only some infinite marked path, without the required displays of the two-branch test. [Paired binders](2026-12-14-head-test-limit.md) still limit the application to [historical EP](../research/claims/C089.md). The unbounded context in the dependent-domain problem is unrestricted throughout. The [printed replacement](../research/claims/C001.md) remains refuted.

Can the checks be strengthened through the **fields** of a computed product, so that the product returned by r₀ no longer hides the difficult application, while still permitting every use of the actual argument in the dependent codomain?
