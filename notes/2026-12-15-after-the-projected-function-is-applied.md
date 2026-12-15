# After the projected function is applied

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7743883338) · [Historical problem](../research/problem.md)

**Result.** Historical expansion postponement (EP) is equivalent to [one fixed normal source with two normal images determined by one term](#fourth-test-one-fixed-normal-source-with-two-parameters). This uses an open supply. A [fixed closed projection](#fifth-test-a-fixed-closed-projection-before-the-three-arguments) can be placed before the call, with an R-sorted assignment available at every earlier prefix. In the [example where deferral is necessary](#sixth-test-can-one-choose-when-to-defer), it can be delayed to any prescribed finite depth along the selected line. **Historical EP remains open.**

## Plan before investigation

In the [forced deferral example](2026-12-15-numbered-copies-in-a-dependent-return.md#eighth-test-what-is-forced-on-r-proofs-themselves) the function's hidden product can be left unexposed when introducing a lambda. Ask whether a subsequent application can force the next suspension into the actual returned assignment in all R typings. Check both copies of the type in the selector, the assignments available before any contraction, and the ordinary formation of the resulting fields with free variables. Try to recover an exact argument across a genuinely dependent return or construct a persistent failure. Compare [C089](../research/claims/C089.md), [the finite opening bound](2026-12-15-before-the-next-identity.md#third-test-a-bound-from-just-the-first-exposure), [the two-branch condition](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation), [C040](../research/claims/C040.md) and [paired binders](2026-12-14-head-test-limit.md). Test the positive controls independently, retaining arbitrary context lengths. Pivot within eight unsuccessful attempts.

## First test. Recover the actual argument exactly

Use ordinary D and reduction-only R in any pure type system. Let f a₁ … aₖ have an R proof. Strip assignment reductions from the successive applications, retaining the product assignment U of f used at the first application. For k = 0 just take any assigned U of f. Suppose that in the open syntax, before supplying anything,

    U ↠ Πx₁:A₁. … Πxₖ:Aₖ.B .

Then there is an R proof at **exactly** B[a₁,…,aₖ]. The declarations Aᵢ may depend on all the earlier names. Compare this product tower with the product actually used in the original proof, then compare the two returns after supplying the first actual. These returns are convertible. At the next application the old return may have taken assignment reductions. Product projection still gives conversion of the domains. Join the new domain to the old argument assignment, reduce **only that domain** in the new product and reduce the argument assignment. Apply with the original term. Its new return is the literal instance of the rest of the tower, still convertible to the corresponding old assignment. Iterate. At k = 0 this is just assignment reduction.

This is the [normal-return rule](2026-12-15-restoring-sort-names-along-products.md#extra-exact-assignments) and [C088's domain change](../research/claims/C088.md#1-a-normal-call), phrased to allow a nonnormal B at a particular reduct of U. In particular if U **compares** with an open tower ending in a normal B, this works with the same final B. Use confluence on the open expression. The domain fields can change independently, and B in the common reduct is unchanged. The return after substitution need not be normal. A useful case is B = xⱼ. In ★ we can use any ordinary typing of f with this tower, by ordinary uniqueness and R soundness. For other specifications one needs the chosen assignment class or some other argument giving the comparison. There is no assumption of functionality in the preceding calculation.

### The two components of a projection

Take the Church pair in the [projection lemma](2026-12-15-numbered-copies-in-a-dependent-return.md#kernel-check-of-the-four-cases). In any table suppose

    p ↠ λR:K.λk:(L → M → R).k a b
    Γ ⊢R p T s : W .

Then Γ ⊢R p T s : T. This does not require s to be a selector. Indeed invert at p in the proof at W. By ordinary soundness, subject reduction to the displayed pair and generation at the variable call, the product used there compares with a tower ending in the variable R. Use the first test. The judgment also contains a typing of T as an argument, whose assignment compares with K. In particular when K is a literal sort T has **that R sort**. This is true with the untouched application as subject. Applying it after the first contraction would need a separate argument.

For a second projection the first argument T and the selector's annotation Z can be different. The proof recovers T. If T:e and Z:e by R, and p has an R assignment convertible to ΠR:e.(L → M → R) → R with M convertible to both, we can also **construct** the needed application in ★. Take the first selector annotation L′ R-sorted and convertible to L. The selector λx:L′.λy:Z.y has exact R type L′ → Z → Z by lookup and formation. The two domains at application agree up to conversion, so we have an R proof and the preceding recovery applies. No conversion inside Z's formation is required.

### Kernel check

Every product assigned to p T s also reduces **from T**, by the [first case of the projection calculation](2026-12-15-numbered-copies-in-a-dependent-return.md#a-projection-assignment-calculation). Here both directions were checked together. Take exactly the [Lean input and replacement of private helpers](2026-12-15-numbered-copies-in-a-dependent-return.md#kernel-check-of-the-four-cases) through openPath, stopping just before `theorem reply`. Append the following. Here t is T and the pair's fields are written under the binders. Lean 4.33.1 on stdin at local f57d198 reported only propext and Quot.sound. The result requires only a reduction of p to the indicated syntax. It does not assert a sorting of any product reply.

```lean
theorem recover {W : Tm S} (h : R P Γ (app (app p t) s) W)
    (pair : Red p (lam X (lam (pi L (pi M (var 2))) (app (app (var 0) a) b)))) :
    R P Γ (app (app p t) s) t ∧
    (∀ {D E}, W = pi D E → Red t W) := by
  obtain ⟨_, _, f, y, o⟩ := Pair.appInv h
  obtain ⟨_, _, g, x, i⟩ := Pair.appInv f
  obtain ⟨_, E, l, v⟩ := openPath g pair
  have m := mapHead l (single t)
  obtain ⟨_, _, eq, r, z⟩ := (m.factor i).pi_inv
  cases eq
  have w : Head ((E.sub (lift (single t))).inst s) t := by
    have j := mapHead (mapHead v (lift (single t))) (single s)
    change Head _ ((t.ren Nat.succ).inst s) at j
    rw [inst_ren_succ] at j
    exact j
  constructor
  · have mid := Has.reduce rfl (Has.app g x) (m.red.trans (.pi r .refl))
    exact Has.reduce rfl (Has.app mid y) w.red
  · rintro D H rfl
    exact w.factor ((z.sub (single s)).trans o)
#print axioms recover
end FrontierResearch.SecondReply
```

## Second test. Locate a failure after the actual arguments

Fix an arbitrary pure type system. For an assignment U and actuals a₁,…,aₖ, use out(U,a) for the following partial function of raw terms. Start at U. For each next aᵢ, take the first product by weak-head computation and replace the current type by its codomain instantiated at aᵢ. Return the final term without any further evaluation. In particular out(U,[]) = U.

Here are three useful facts, including the direction needed with an actual substitution.

* Given R typings of the operator at U and arguments with assignments convertible to the successive domains, the unchanged call has R assignment out(U,a). At each step join just the domain. Also every assignment obtained from **this** initial U by intervening assignment reductions, the applications in order and final assignment reductions is a reduct of out(U,a). Existence of this latter calculation implies that out is defined. Use head standardization and [factorization](../research/claims/C038.md#1-the-descent-test) at each product. Conversely every reduct of out can be assigned given the argument typings above.
* For any substitution σ, if the left side is defined we have

      out(U,a)σ = out(Uσ,aσ).

  Every step that was taken remains a weak-head step. The reached products stay products. The last return was never inspected. This remains true if σ creates redexes in any or all of the actuals.
* Replacing U by a convertible V preserves definedness when out(U,a) is defined. All corresponding domains are convertible, and so are the outputs. In particular, arguments originally checked against some intermediate product reductions still qualify for the first fact at V. Use confluence, standardization and product comparison once for each argument.

Take **any** R proof of m:T in Z. Let Γ be R-valid, and σ supply terms in Γ with R assignments convertible to their specialized declarations. Neither context need be normal, nor need any of the terms. Below a binder use the actual specialized written declaration and fix the variable. This extension is used only after obtaining its R validity.

In the proof look at lambda introductions, including introductions inside proofs of product formation. Consider those whose immediate body is a free parameter of Z applied to a list of arguments, possibly empty. Use A for that parameter's lookup type at the site, a for its list and B for the body assignment used at the introduction. Check there whether for **some** R assignment V of the supplied head, convertible to Aσ, we have

    out(V,aσ) ↠ Bσ .                                               (1)

Use the images in the extended scope. A sufficient version which can be tested before proving validity just takes V in Γ and weakens it. No condition on a call used solely as an argument, or on a variable bound in m, is meant. The proof's auxiliary sortings can introduce their own binders, also kept fixed.

**If all these checks hold, mσ has an R assignment reducing from Tσ.** In particular at a sort mσ itself has that exact R sort. Test (1) can cover different numbers of applications at different occurrences of the same variable.

Use the equivalent rules in R-valid contexts with lookup, weakening admissible and introduction using both separate formation inputs. These rules follow by inverting the product premise and pushing weakenings to leaves. In this presentation all domains needed under binders are available as explicit premises. Induct upwards through the proof.

1. Lookup of an old variable gives an assignment convertible to the required one. Join them and use the common reduct as the new assignment. Lookup at a new variable, an axiom and product formation can all keep the exact assignment. At a product, first recover the domain's sort, then extend by it. An assignment reduction uses confluence with the original reduction after substitution. When the earlier answer was exact the entire reduction can be replayed.
2. Application preserves the conclusion. A reduct of the requested product still has the two fields reduced from it. Join its domain with the argument assignment, keeping the reduced codomain unchanged. When the function's assignment is available exactly, one can in this way obtain the exact instantiated original codomain too.
3. At introduction recover the domain sort and, in the extension, the proof of Bσ at its old sort. For the body we need the **exact** Bσ. Any application spine starting with an axiom, product, earlier introduction or new variable keeps its exact assignment by the preceding clauses and induction. For a spine starting at an old variable use the three facts above. Apply them to the original body proof starting at lookup, allowing all intervening assignment reductions. The specialized argument proofs by induction have assignments convertible to the specialized old ones. Therefore (1) suffices, with the same actuals. We can introduce with exactly the old product specialized.

Here the strengthened induction gives exactness whenever the subject's left application spine starts elsewhere than at an old variable. It includes the case of no applications. There is no separate recursion on an inferred assignment. Every original premise of step 3 belongs to the finite R proof.

For a normal declaration A this has a simple consequence. At a tested site with k arguments suppose A starts with j ≤ k products and the open field left at j is B₀. If B₀σ is normal then any V works in (1). In the first j applications the two calculations can be made to agree on precisely B₀σ with the actual arguments inserted. This follows by the first test in the target and by the literal j products in the source. Any further applications can repeat the calculation with that assignment. In particular if no V works in (1) for a call with k literal products available, the open field **after those k products** still has a redex after σ alone. In [C089](../research/claims/C089.md#a-required-call-inside-a-declaration) an application of an older lambda-supplied parameter must then occur in that remaining field. A change confined to the consumed domains cannot explain the failure. This concerns an occurrence somewhere in the proof, possibly inside an auxiliary sorting.

**A stronger argument needs care.** At the first failed exact recovery, the whole specialized product Πx:Dσ.Bσ already has its original R sort, and the body has a typing below Bσ. We might try to conclude that at some such occurrence no out(V,aσ) has a common reduct with Bσ of the original R codomain sort. A sorted common reduct would suffice at this introduction. But its use could lose exactness at an enclosing one. The induction above does not prove that stronger conclusion. Here is a setting where we can go further.

## Third test. All choices of a sorted return

Use an [exact normal derivation N](2026-12-15-identity-self-loop.md#exact-normal-derivations) for m:T. It uses the common rules with all subjects, assignments and declarations normal and no assignment changes. Use the same supply conditions as in test two. In particular the target context, assignments and images can still be nonnormal. We do **not** assume that every R proof of a normal term can be written this way.

If no R assignment of mσ reduces from Tσ, some lambda in the proof has an immediate body z a with z an old parameter. In a valid specialized scope we have all the following, using the notation of test two.

* Bσ has an R sorting at the prescribed codomain sort q of this introduction. The written domain and whole specialized product have their prescribed R sorts too.
* The actual call has an R assignment reducing from Bσ. But **no R assignment of that call convertible to Bσ has R sort q there**. In particular for **every** V as in (1), out(V,aσ) has **no reduct** of R sort q there.

The lambda λx:D.z a can be at the end of a block of consecutive lambdas. Use q from the formation of the entire block's assigned product, by inversion down the telescope. If necessary the N introductions inside the block can use those formation proofs themselves.

**Proof.** Seek just a convertible R assignment, since it can always be reduced to a common reduct at the end. A neutral spine obtains one by its head and the argument proofs, using the calculation of test two. A sort or product obtains its own literal sort. At a block

    λx₁:D₁. … λxₙ:Dₙ.b         assigned Πx₁:D₁. … Πxₙ:Dₙ.B

take b not a lambda. The displayed assignment is forced in N. Read the original product formation to the bottom, taking the sorts of the Dᵢ in order and the last input q at B. First transport the formation components by induction, lifting at each actual specialized domain, then transport the terminal body. All are proper premises or obtained by descending further in them. At the sorts this recovers the exact sort as usual. If the terminal body can be assigned **any** C convertible to Bσ with C:q in R, use that product field throughout the block. All products can be formed in reverse order at the prescribed sorts using the same rules. Introduce with those products to obtain a convertible assignment for the block. There is no application with a lambda at its head in N.

Thus a first failure here requires that no such C be available. Starts at a sort, product or new variable can reproduce Bσ exactly. At an old variable the argument premises have already succeeded. Every out in the claim is assignable by application, can be reduced to agree with Bσ and must lack every reduct of R sort q. This proves the assertion. The argument works for multivalued tables. It uses exact normality only on the source side. It leaves open loss of a different sort or success through reduction of the subject.

In particular when the head images have assignments convertible to the specialized declarations and R-sorted at the required sort for a bare use, the terminal obstruction has a **nonempty** list. For a nonempty list the condition just on Bσ itself can be misleading, even when the actual function and its assigned product are both R-typable. We next give an equivalent test which has all these features simultaneously.

## Fourth test. One fixed normal source with two parameters

Use [C089](../research/claims/C089.md#tests), in Ω⁺ for historical EP in all systems, or ★ for EP there. Choose **any** lower bound ℓ on the target length. Use the added sort e or the sole sort respectively. Fix the following normal types and terms.

    H = ΠX:e.X → X          i = λX:e.λx:X.x
    A = e → e               a₀ = λx:e.x        a₁ = λx:e.e → x
    G = A → H → e           C = ΠF:G.F a₁ i
    K(Y) = (e → Y) → e .

Use the following single normal telescope and normal expression.

    F:G, z:C → e → F a₀ i    ⊢    S : e
    S = Πh:C. Πk:K(F a₀ i). k (λd:e.z h e) .

The telescope and judgment have N proofs. Indeed all the constant types have sort e by e:e and the product rule at e,e. We have i:H, both aⱼ:A and F aⱼ i:e from the exact introductions and applications. The return of z h e is F a₀ i and the product e → F a₀ i forms at e, as required to introduce the argument of k.

In any R-valid target Γ with |Γ| > ℓ take a **normal lambda** f with Γ ⊢R f:G. Require

    W = f a₁ i       U = f a₀ i        W ≡ e → U .

Give F and z the following two normal images.

    f                 λh:C.h f .

**The question whether S at just these supplies always has some reduct with some R sort is equivalent to the corresponding historical EP.** There is only one varying term f in the two images. It may have free variables in Γ. This uses the **open** version of the sorted test, with no bound on Γ. Both images have R-sorted R assignments. Indeed W and U have R sort e, h f has exact assignment W and the second image has assignment C → W by formation and introduction. This is convertible to the requested declaration. Therefore the images are a C089 supply. EP implies even sorting the unreduced instance at e by ordinary substitution and EP at that literal sort.

### Why this suffices

If EP fails take a failed [Seven](../research/claims/C089.md) with normal source Z, supply σ in Γ and |Γ| > ℓ. Its older segment has **closed normal** actuals with convertible R assignments in the empty context. Its younger variables remain variables with R-sorted convertible declarations. The last two g,k₀ remain in place. Write

    E = k₀ (λd:e.g e)                Z ⊢R E:e .

Here E(σ) is the same seven nodes, with **no R typing whatsoever** in Γ. The letter E in Γ below means that expression. Keep the k of S distinct from k₀. We do not need N proofs in the input Seven. Take

    L = ΠZ.e
    f = λo:A.λp:H.p L (λZ.o E) σ .

The telescope bound in λZ.o E is a fresh copy. The actuals σ feed the result of p L (λZ.o E) in order. We have L:e and λZ.o E:L by the source proof and the product rules (s,e,e). Hence the body has R sort e. Indeed p L takes the indicated argument at L and returns exactly L. Consume σ with the joined domains of [C088](../research/claims/C088.md#1-a-normal-call), leaving e. Two introductions give f:G. All subterms are normal. In particular the use of o **inside** the abstraction over Z is at a variable head.

By weak-head evaluation, with **no steps in the arguments**,

    f aⱼ i  ⇝  i L (λZ.aⱼ E) σ  ⇝  (λZ.aⱼ E) σ  ⇝  aⱼ E .
    W ⇝ e → E                      U ⇝ E .

Thus the required comparison holds. Both endpoints are normal. The body at d in the specialized S has exactly two possible reducts

    (λh:C.h f) h e                  h f e .

The first contracts to the second, which is normal. **Each has exactly one R assignment, E**, under h:C and arbitrary additional valid extensions, including the ones needed for the proof below. For h f use the variable spine calculation. Every assignment reduces from W. At the introduction in λh:C.h f the same calculation applies. Since W is independent of h, reducing that introduction product and supplying h gives only reducts of W again. The product needed to consume e must therefore be e → E by factorization and normality. Application returns E and every further assignment reduction leaves E. Both calls indeed have that assignment by first using W exactly and reducing it.

In any reduct of the specialized S, h still has declaration C, k has some reduced declaration and the neutral head k retains the lambda with the indicated body. Its introduction in any R typing would sort E in that extension. Strengthening removes d,k,h to give an R typing of E in Γ, a contradiction. In particular changes to the checker's domain, even to a term with no sorting, offer no escape. This proves sufficiency. It also proves the equivalence if f is restricted to the displayed construction from **any** Seven data satisfying the source and supply premises.

### Boundary and simpler forms

A source telescope of length at most one always passes the sorted test by [C089](../research/claims/C089.md#a-required-call-inside-a-declaration). Thus if EP fails, two is minimal here. This is about open images in arbitrary R-valid Γ. There is no conclusion that two **closed** images suffice there. The original possibly long closed supply and all the local variables are still present inside f in the proof of sufficiency. Every nontrivial comparison can be made at the second image. The first is exact. The second image is a lambda on the same fixed normal domain C as its requested type. After its first argument, the actual assignment W and the requested assignment e → U are both R-sorted. At the second argument, the actual return is forced down to E. The still R-sorted requested return U need not be obtainable. This sharpens the [one changed arrow](../research/claims/C095.md) and [unique assignment](../research/claims/C115.md) controls in the direction of the number of varying terms and the form of the source. It does not impose their other restrictions.

One may instead ask for **any R typing** of the normal term

    λd:e.h f e          in Γ,h:C

whenever f is a normal lambda of R type G and W reaches a product with domain convertible to e. Even the comparison with U is unnecessary for this version. Ordinary application and formation give an ordinary typing of the lambda by ordinary subject reduction at W and substitution at e. EP supplies the requested typing. Conversely the same failure would exclude it by the unique assignment argument. This variant was suggested in review. With open arguments it also follows by adapting the [earlier closed test with an identity](2026-12-15-before-the-return-product.md#eighth-test-one-fixed-declaration-and-no-assumption-of-six). Its new use here is to realize the loss **after applying a normal lambda image** in the fixed two-parameter source. A different two-parameter supply keeping z a variable is possible by adding z:C → W in Γ and weakening f. The same argument uses variable inversion at z instead.

### Kernel check for all reductions of the call

Here is a more general calculation. Give a variable j the lookup type ΠF:G.B in the actual scope. Write send for λh:(ΠF:G.B).h f. For any arguments f and a, if B[f] has first product Πx:A.D, **every** R assignment of **every** reduct of

    send j a

reduces from D[a]. Instantiate B = F a₁ i, a = e and D the weakening of E in the preceding construction. This portion does not use f's normality, closed constants, or any initial typing besides the lookup. [Track](../formal/FrontierResearch/FixedPredicateTrack.lean#L11-L20) quantifies over both reducts and assignments. The earlier product B[f] likewise bounds all assignments at just send j. The local de Bruijn index j accommodates any valid suffix.

Lean 4.33.1 on stdin at f57d198. An initial elaboration attempt missed the namespace of Lookup and let Lean insert the implicit reduct and assignment arguments too early. The following passed, with only propext and Quot.sound in the axiom report.

```lean
import FrontierResearch.FixedPredicateTrack
namespace FrontierResearch.Passing
open Tm Regular FixedPredicate TwinStream
open ExtraArgument.Fixed (NF)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {j : Nat}
  {G B f A D : Tm S}

def send (G B f : Tm S) := lam (pi G B) (app (var 0) (f.ren Nat.succ))

theorem applyToVar (l : Lookup Γ j (pi G B)) (f : Tm S) :
    Track P Γ (app (send G B f) (var j)) (B.inst f) := by
  have t : Track P Γ (send G B f) (pi (pi G B) ((B.inst f).ren Nat.succ)) := by
    apply abstraction
    intro X r
    have g : Track P (X :: Γ) (var 0) ((pi G B).ren Nat.succ) :=
      fun h d => (r.ren _).trans (variableAt .zero h d)
    rw [ren_inst]
    intro n U y d
    exact g.neutral .nil (fun h => by cases NF.var.frozen h) (f.ren Nat.succ) y d
  have a := t.call (a := var j) .nil
  rw [inst_ren_succ] at a
  apply a
  change Track _ _ (app (var j) ((f.ren Nat.succ).inst (var j))) _
  rw [inst_ren_succ]
  intro n U y d
  exact Track.neutral (variableAt l) .nil (fun h => by cases NF.var.frozen h) f y d

theorem track (l : Lookup Γ j (pi G B)) (h : Head (B.inst f) (pi A D))
    (a : Tm S) :
    Track P Γ (app (app (send G B f) (var j)) a) (D.inst a) := by
  intro n U y d
  refine Track.neutral (applyToVar l f) h ?_ a y d
  intro X b p
  have t : Head (app (send G B f) (var j)) (app (var j) f) := by
    apply Head.cons .root
    change Head (app (var j) ((f.ren Nat.succ).inst (var j))) _
    rw [inst_ren_succ]
    exact .nil
  obtain ⟨_, e, _⟩ := ContextForce.spine (factor t p)
  cases e
#print axioms track
end FrontierResearch.Passing
```

## Fifth test. A fixed closed projection before the three arguments

Take the same fixed constants as in test four. Put

    T = ΠF:G.C → F a₁ i             b = λF:G.λh:C.h F
    p = λR:e.λk:(e → T → R). k e b
    s = λx:e.λy:T.y                 r = p T s .

Here p,s,T,b are closed and normal, with exact common-rule typings. For b, h F has exactly F a₁ i by lookup and application. Thus b:T, and k accepts the two arguments. We have r:T by the two applications. Take a normal lambda f:G by R in Γ with W = f a₁ i reaching e → E by weak-head evaluation, with E normal. Extend by h:C and write

    r f h e .

This works for any such f, without any requirement about U. In particular it applies to the f constructed in test four. The same statements apply under any further valid declarations.

**Each reduct of each prefix through r f h admits at least one R-sorted assignment. Every reduct after the last argument has exactly one R assignment, E.** Consequently in Ω⁺ and separately ★ the existence of an R typing of E in Γ on all such inputs is equivalent to the respective EP. So is the existence of an R typing at **any reduct** of λd:e.r f h e. For necessity use ordinary subject reduction to e → E in the typing W:e and remove the unused variable, then apply EP at the ordinary sort. For sufficiency use test four, including the unbounded target lengths. Any choice at the last lambda requires an R sorting of the unique assignment E. Strengthen to Γ.

Here are all the phases and the assignments retained for them.

    p T s   →   (λk:(e → T → T). k e b) s   →   s e b
            →   (λy:T.y) b                    →   b      : T
    b f     →   λh:C.h f                                : C → W
    (λh:C.h f) h  →  h f                                : W .

Each line describes a prefix still carrying any trailing operands. Each step is the **only** available contraction at the time if that many operands are present. The result of the last line applied to e is normal. The indicated typings follow by application and formation directly. In particular W itself is R-sorted without opening its product.

For uniqueness after e we give an argument which also works when the only-step calculation does not apply to the projection. Say that m is tracked by V if every R assignment to any reduct of m in the designated context reduces from V. The pair projection r is tracked by T. Indeed b is tracked by T by introduction and the variable application in its body. At the second argument of the pair the selector returns its second input with annotation T. The kernel calculation below checks these transfers with arbitrary reductions. From track at r use [Track.call](../formal/FrontierResearch/FixedPredicateTrack.lean) or split at contraction with the actual f. Before contraction of that application, all assignments are below C → W, by tracking, product projection and substitution. After contraction any reduct is below λh:C.h f by head factorization at b and substitution, and its assignments are still below C → W by the variable spine. At h and then at e the same proof as in test four now applies. If contraction with h is possible, the function has reached a reduct of λh:C.h f. The body h f cannot contract with e. This proves uniqueness since e → E is normal.

This example can use one fixed p,T,s and normal first argument throughout a test of EP. The necessary obstruction is in a **later** application, after an exactly accessible dependent return. It cannot be ruled out by recovering the sort of the type argument to the pair, even at every reduct of the partial calls. It remains conditional. There is no known failing f here.

### Kernel check of the transfer through the pair

For an arbitrary PTS let receive K L T a b be

    (λR:K.λk:(L → T → R).k a b) T (λx:L.λy:T.y) .

If b is tracked by T, receive is tracked by T. This time the two copies of T in the inputs and the one in the pair agree **initially**. All subsequent compatible reductions are unrestricted. There is no assumption of normality, equality of different reducts, formation or validity. The theorem transfers bounds, not existence.

The next input reuses parts of the [previous projection check](2026-12-15-numbered-copies-in-a-dependent-return.md#kernel-check-of-the-four-cases). Replace the line `-- insert` by the code from `def takeSnd` up to but excluding `theorem field`, then from `def pairAt` up to but excluding `theorem pairAgain`. The first attempt failed to specify the context and specification at the last call. The following passed with Lean 4.33.1 on stdin at f57d198 with only propext and Quot.sound.

```lean
import FrontierResearch.FixedPredicateTrack
namespace FrontierResearch.SecondReply
open Tm FixedPredicate TwinStream
open NormalReturn (arr)
open ActualIdentity (ident)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {b T : Tm S}
-- insert
def receive (K L T a b : Tm S) :=
  app (app (lam K (pairAt L T a b)) T) (takeSnd L T)

theorem projectTrack (K L a : Tm S) (h : Track P Γ b T) :
    Track P Γ (receive K L T a b) T := by
  have v : Track P Γ (lam K (pairAt L T a b))
      (pi K (arr (arr (sh L) (arr (sh T) (var 0))) (var 0))) :=
    abstraction (fun _ => stay _ _ _ _ _)
  have w := v.call (a := T) .nil
  rw [send] at w
  simp only [inst, NormalTelescope.arrSub, sub, single, undo] at w
  have top : Head (app (lam K (pairAt L T a b)) T) (push L T T a b) := by
    apply Head.cons .root
    rw [send]
    exact .nil
  have z := Track.call (a := takeSnd L T) (w (stay L T T a b)) top
  simp only [inst, sub, single, undo] at z
  apply z
  have k : Head (app (takeSnd L T) a) (ident T) := by
    apply Head.cons .root
    simp only [inst, ident, sub, undo, lift]
    exact .nil
  have m := Track.call (P := P) (Γ := Γ) (a := b) (selected a L T) k
  change Track P Γ b ((T.ren Nat.succ).inst b) → Track P Γ (app (app (takeSnd L T) a) b) ((T.ren Nat.succ).inst b) at m
  rw [inst_ren_succ] at m
  intro n X d y
  exact m h d y
#print axioms projectTrack
end FrontierResearch.SecondReply
```

## Sixth test. Can one choose when to defer?

Return to ★ and the **same** closed [W₁ of the forced deferral theorem](2026-12-15-numbered-copies-in-a-dependent-return.md#eighth-test-what-is-forced-on-r-proofs-themselves), without applying it to new arguments. In any R proof at any reduct, some lambda body which weak-head evaluates to a lambda is introduced at an assignment which is an application. Its assignment has a product reduct. At every step we exploited just the occurrence of another lambda inside any chosen product. Can that proof force an early stop?

Recall exactly the visible syntax, permitting weakening of the closed inputs. Each displayed occurrence has the form

    Q = Πg:((e → X) → e). P (λd:e.r) .

Here P is g or (λv:D.v) g with D convertible to the declaration of g. At this occurrence X is the first-entry projection. The value r has the form p T s with s a second selector, and T a first-entry projection. Before changing the subjects each of these computations continues as follows.

    X ⇝ Πa:Q₁.e       T ⇝ Πa:Q₂.e        r ⇝ λa:Q₃.e .

Each of Q₁,Q₂,Q₃ has its **own** data of the displayed form. We use the [marking of the two projections](2026-12-15-numbered-copies-in-a-dependent-return.md#which-projections-must-be-tracked). For X, retain also the copy of the first-entry projection in the declaration of g. It too is written at the product output on the same input A as T(A) and r(A), gets the same source substitutions and is not inspected in the head computation producing that Q. Variable insertions inside X can differ. A first-entry argument of r and its copy in the selector can also be different. All these observations refer to the runs from the chosen W₁, with their labels, before arbitrary reduction. In particular no equality of independent realizations is needed. The pair head p in r reaches a pair with first declaration e as in test one.

### Prescribe a depth in the proof, without changing the subject

For **every** n there is an R sorting of W₁ where the descent starting at its displayed λd and entering the domain in the chosen body assignment takes n product choices and **then** an application choice. We prescribe this one line of the proof. Other subproofs can contain their own deferrals.

Use the [end tests J and J⁻](2026-12-15-supplying-an-argument-last.md#fifth-test-ask-for-a-sorted-assignment-before-a-supply) on W₁. J holds by the selective expansion used there. In particular an argument on a path has J, and a lambda body on it has J⁻, since only at the root of the body can an end test be missing. Head evaluation preserves J⁻. A first product acquires J, and a reached lambda has J on its domain. At a subterm that has J and ordinary type e, the identity map gives R sort e in the R-valid scope. This uses that a pair at e gives a convertible assignment which reduces to e, and a variable in a valid context supplies a pair by lookup.

At Q use its R sorting to obtain the body typing at r in the extension by g and d. By test one r has **exact R assignment T**, and T has R sort e there. If n = 0 use this assignment at introduction. It is an application. Otherwise T is an argument and so has J. Its first product has J and its domain Q₂ has J in that same scope. Use the induction at Q₂ and form Πa:Q₂.e at e. Reduce the assignment of r to precisely this product and introduce at d, forming the required product over d with that very sorting proof as codomain proof. This makes the next selected domain the one already treated by induction. In each case restore the typing of P (λd:e.r) at e by reusing the typing of P in the original proof. Its domain converts to the new argument assignment by ordinary uniqueness. Join just the domains for application. Its result still reduces to e since it is ordinarily convertible to e. Finish Q by product formation. All calls of the induction are in the original valid scopes with the indicated weakenings.

It follows that tracking the first product at this chosen line to any predetermined finite depth cannot distinguish the example from unlimited success. The previous impossibility of continuing throughout a finite proof still applies.

### Prescribe both sides in the subject

There is also a binary choice of reductions **on the term itself**. At any visible Q one may independently leave X alone or run it to the displayed product and continue at Q₁, and leave r alone or run it to the displayed lambda and continue at Q₃. Every finite set of these instructions, requiring the intervening openings, gives an R-sorted reduct of W₁. There is no obligation to change a copy inside D.

Indeed X is a product field and has J, and r has J⁻ as above. Hence Q₁ and Q₃ have J, for Q₃ using the written domain at the exposed lambda. The closed fields of the original Q remain independent of g,d. These two names are local to the template and do not occur in the earlier declarations copied by expanding the inputs. The source substitutions at each preceding calculation have also taken place outside their scopes. Thus a sorting of the new Q₃ can first be obtained under the **old** g,d. Drop those unused variables and weaken it under the changed g,d. This is [R strengthening](../formal/FrontierResearch/Thin.lean) on the subject of the sorting.

Induct on the instructions. The new X′ still has sort e, by the old proof or formation with the new Q₁. Extend by the new declaration of g. For the unchanged r take r:T as above, removing the unused names first. For an opened r take λa:Q₃′.e at Πa:Q₃′.e, using the induction for Q₃′. These assignments have R sort e. They are convertible to X′ by ordinary typing of the original Q, uniqueness and reduction. Thus one can introduce at d. When P is wrapped, D still has an R sort by inversion at its lambda in the original proof and independence of g. We can type the same wrapper applied to the changed g, since its input compares with the new declaration. In either case P has an assignment convertible to (e → X′) → e. Join domains once more and form Q. This completes the induction.

This statement allows asymmetric depths on the two sides of the **ordinary** output Q. It does not concern all compatible reductions inside a projected input or all intermediate stops, and it gives no implication from success on finite cuts to existence of a uniform proof. These are different branches from the ones required in the [two-branch head test](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation).

## What remains

An attempt to remove the dependence on f in the second image by using just the closed b of test five would require declaring an additional parameter of b before its other arguments. The two types would then have to agree **generically** in that parameter. For example F a₁ i cannot compare with e → F a₀ i for variable F, by rigidity. The comparison in test four is only at the actual f. This prevents that simplification. Restricting the two inputs to be closed is also unjustified. Over closed f the shorter normal subject in test four has just a normal declaration C, so [C103](../research/claims/C103.md) would already apply under Six. No implication from Six to EP is used here.

Tests two and three control where one must look at the specialized argument list. Test four makes every assignment at that place compulsory on the conditional example. In test five even the preceding projection has an exact normal type. In test six on the other hand a hidden application assignment can be chosen after arbitrarily many exposures. Neither case establishes a term sustaining the required two branches. The [paired-binder example](2026-12-14-head-test-limit.md) still prevents inferring the required display just by inspecting a failed judgment. The [printed rule](../research/claims/C001.md) is refuted separately.

**Next question.** For a single f of test four, can a computation of the **open** f o i to o E with o:A fresh be made to supply a sorted reduct of E? In the failure construction the computation up to o is common to a₀ and a₁, and E is independent of o. This removes the need to guess a common reduct of two different outputs. The transport across the binders consumed in that common computation is still missing.

These are informal proofs with the three indicated Lean checks of local implications, run in `formal` using `lake env lean --stdin` with one thread. Independent read-only review covered tests two and three with the multivalued rules, the construction and equivalence of test four, the projection transfer and the two finite prescriptions in test six. The required conversion class at a bare use and the existential choice of a sorted prefix assignment are explicit following review. No kernel check of the full equivalences or of the infinite family is claimed.
