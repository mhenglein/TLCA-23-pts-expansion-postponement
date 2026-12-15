# Can a call supply both a type and its inhabitant indefinitely?

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7737152041) · [Problem](../research/problem.md)

## Route before investigation

The [principal assignment obstruction](2026-12-15-sorting-the-principal-assignment.md#fifth-test-can-the-final-operand-be-made-permanent) forces an earlier operand to depend on the future head when a fixed ambient head keeps returning a suspended call. Start with the most direct way of enforcing this, in ★ with e its sort. Put

    j : ΠT:e.(e → T) → e
    g : ΠT:e.Πu:(e → T).j T u .

Can an ordinary b₀ start a sequence

    bᵢ ⇝ g Tᵢ₊₁ (λd:e.bᵢ₊₁)

for all i? Here ⇝ is weak-head evaluation. Use the actual growing contexts, giving a fresh name to d each time. Check first if this suffices for a negative result. Test an impredicative representation of (T,b), separating projection of T from provision of b. Try to exclude the sequence uniformly by following the conversion forced between the two components. Compare [C018](../research/claims/C018.md), [C040](../research/claims/C040.md), [the two-branch test](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation) and [paired binders](2026-12-14-head-test-limit.md). Keep the [unbounded normal supply](../research/claims/C089.md) in view. Pivot within eight unsuccessful tests.

## First test. What the given type records

Call a term productive when one can repeat this observation without end.

    b ⇝ g T u          continue at u e .

The application to e fixes a single branch in the value field. The property uses only the term, with g fixed, and is invariant under conversion. Indeed define the successive finite tests by depth, accepting every term at depth zero. A neutral g head persists in a common reduct, and its arguments are then respectively convertible by head factorization and projection. Apply the induction at u e. Our original sequence implies productivity by substitution of e for each fresh d. At this point we allow u not to be a literal lambda.

If a productive b has an ordinary assignment A then

    A ⇝ j T′ u′          T′ ≡ T     u′ ≡ u .

This follows by generation and ordinary subject reduction at b, then confluence and head standardization at A. In particular u′ e is productive at T′ up to conversion, so the same observation repeats in the **first** argument. One can also see the converse at the level of existence. If an ordinarily sorted A reaches j T u and u e is productive then g T u is productive, with its ordinary typing by generation at the call of j. These implications use only the two declarations and their ordinary formations. The fixed-variable comparisons need no functionality.

Productivity alone would not supply an infinite descent on an R proof. The assignment of b could already have a sorting **before** its j head is exposed. For a sufficient negative test in ★ with literal lambdas, require the following extra property in the original sequence, under unused weakenings. For every reduct of bᵢ every R assignment contains the actual λd:e.bᵢ₊₁ up to reduction, with the enclosing variables preserved. Here restrict to occurrences under fresh extra binders which do not change those declarations. Then λd₀:e.b₀ (d₀ fresh and unused) has no R typing. At an introduction the sorting of its body assignment must type the retained lambda by the formation and subterm premises. Continue to that introduction in the strict subtree. This contradicts finiteness as in the [principal assignment calculation](2026-12-15-sorting-the-principal-assignment.md#lower-bound). The initial lambda is ordinary by correctness. There is no assertion of the extra hypothesis merely from the form of a reduct of A.

## Second test. The missing projection

The [head replacement lemma](2026-12-15-equality-at-a-head-display.md#third-test-keep-the-original-assignment-during-the-actual-head-computation) rules out a general method of producing the two components. In ★ suppose that in an ordinary context we have a type E and ordinary terms

    pair : ΠX:e.X → E
    t    : E → e
    v    : Πp:E.t p .

It is impossible that, for fresh X:e and x:X, we have

    v (pair X x) ≡ x .

Even the projection equation t (pair X x) ≡ X need not be assumed. The proof allows divergence elsewhere, including in the type E.

Indeed in the larger context with fresh p:E consider v p : t p. Use just the substitution p := pair X x. Its image has the original declaration type and the substitution is idempotent. Since x is normal, the assumed conversion gives a reduction to x, hence a head computation to x. Replay this computation while **retaining the assignment t p**. At a head occurrence of p supply pair X x only there, preserving the typings of the operands, and use ordinary subject reduction at the beta steps. The head replacement lemma gives x : t p in this same open context. Variable generation forces X ≡ t p, impossible because t p contains no X. This proof extends to any ordinarily typed code and projection in the indicated scopes, not just closed combinators or a Church definition of E.

For example at

    E = ΠR:e.(ΠX:e.X → R) → R
    pair X x = λR:e.λk:(ΠX:e.X → R).k X x

one can compute t p = p e (λX:e.λx:X.X). There is no corresponding v with the displayed computation, even if arbitrary additional hypotheses independent of X,x are allowed. An axiom providing an inhabitant of t p does not provide its computation. The argument also applies if the code depends on earlier parameters carrying data independent of the fresh X. It does not apply when the second projection needs an extra input whose declaration exposes X before the code is supplied.

## Third test. Project a whole sequence before the supply

In the context of j,g let m:A be ordinary, and use a substitution σ fixing j,g. For the moment change only a single x:D, supplying an ordinary image at D which does not contain x. Allow later declarations in the open context. Do not substitute in A in the following conclusion.

**Claim.** If mσ is productive then there is a sequence of ordinary types with

    A₀ = A
    Aᵢ ⇝ j Aᵢ₊₁ uᵢ₊₁
    (uᵢ₊₁ e)σ productive .

In particular A already has arbitrarily long paths along the **first** arguments of j in the open context. This is a test on every original assignment, not on a selected assignment of mσ.

Indeed replay the first head computation of mσ as in test two. We get an ordinary w:A with wσ = g T u. We can take w to have the form g B f with Bσ = T and fσ = u. If the spine starts at a substituted name x, replace that occurrence by its image one more time. This works also when the image supplies part of the final spine. The actual head is g and x no longer occurs in the replacement. By generation A ≡ j B f. Expose it at j A₁ u₁, comparing both arguments by confluence. The typing of w and conversion give u₁ e:A₁. To see this directly, B and f have the indicated input typings by generation, and one can join the sortings using the ordinary typing of the exposed assignment. Alternatively A is ordinarily sorted by correctness since it converts to a variable spine and cannot be a sort. Thus the exposed expression at j is ordinarily sorted. The required productivity is by conversion of (u₁ e)σ with u e. Apply the same proof at u₁ e with its **open** assignment A₁. This is an induction on the requested observation depth, using determinism to identify the prefixes.

In particular A cannot have a normal form. Otherwise project into a normal form along each of these paths by confluence, strictly decreasing its size. This obstruction does not require a normal form of m, of the image or of any declaration. Nor do we need to know that mσ itself has an ordinary typing if some later declarations were left unchanged.

### Independent or ordered definitions

The conclusion holds just as well for a finite list of definitions bᵢ replacing distinct xᵢ, with bᵢ having the **original** type of xᵢ in the given context. Allow bᵢ to mention earlier defined variables, but no current or later defined name. Take σ to expand all definitions transitively, still fixing j,g. In the head simulation replace a defined head by its **unexpanded** definition. The expanded state is unchanged. Each replacement without an intervening beta step either exposes an undeclared-for-replacement head, leaves a constructor or goes to a strictly earlier defined name. Thus we can expose each next head redex and the final g spine, preserving the open type, as required. This proof allows dependent original declarations whenever the stated typings are actually supplied.

For contrast let X:e, x:X be defined by X := j T u, x := g T u at their **specialized** declarations. Here the first concrete head g is already possible at x although the original X has no j path. An example uses T = e and u = λd:e.e. This illustrates exactly why the argument cannot consume the arbitrary successive substitution of [C089](../research/claims/C089.md). There is no open typing of g T u at X. A later definition could have that typing if given different code, but the conclusion restricts which head it could compute.

## Fourth test. A repeated open call would already be a fixed point

Work in the given ordinary context Γ with j,g. In Γ take E:e and F:E → E. In Γ,q:E let B(q) be an ordinary term. Write T(q) for any expression in this scope. Assume the single **literal head computation**

    B(F q) ⇝ g T(q) (λd:e.B(q)) ,                             (1)

where the displayed d is unused. Both B(q) and T(q) are arbitrary finite syntax. The substitution into B is the application F q as written, without prior contraction. No special form of the original assignment of B is required.

**Theorem.** Neither B(q) nor T(q) contains q, even syntactically. Thus B already satisfies B ⇝ g T (λd:e.B). In ★ a closed uniformly unfolding fixed point operator as in [C023](../research/claims/C023.md) would follow. This does not rule out such an operator. The open obstruction is that no part of (1) can depend on the recursive parameter. Compare [C039](../research/claims/C039.md). Here the first open head of B is not known in advance.

### Replaying all the calls with just one supply

Take a fresh z:E, and an ordinary assignment A(z) of B(z) in Γ,z:E. Weaken by q:E. For n ≥ 1 the concrete computation starting at B(Fⁿ q) performs n observations, each giving a literal lambda with the weakened preceding call as body. Use the **single** substitution z := Fⁿ q throughout. This is legitimate since Fⁿ q has type E by ordinary application. The literal computations follow by substituting in (1). We may apply each intermediate lambda to e.

For each n the replay of test three through these n observations gives open types

    A₀ = A(z)       Aᵢ ⇝ j Aᵢ₊₁ uᵢ₊₁       0 ≤ i < n ,

none containing q. For precision, we also retain the actual replayed operands at every step, not just the comparisons. Start at B(z):A₀. When replay produces

    g D f : Aᵢ ,

we have D ≡ Aᵢ₊₁ and f ≡ uᵢ₊₁. The image of f is the literal lambda at this step, and f itself must be a lambda since the only replacement is an application. The term f e has ordinary type Aᵢ₊₁ by generation and conversion. Continue replay there using the same substitution. Its image takes one head step to the required preceding call. No reduction in a suspended body is being inferred from an equality of types.

At the last observation the image of D is exactly T(q) and the image of f exactly λd:e.B(q). Choose n so large that the raw tree Fⁿ q is bigger than either expression. Then **neither D nor f can mention z**. Consequently

    T(q) ≡ Aₙ(z)             λd:e.B(q) ≡ uₙ(z).

The notation on the right only asserts absence of q. Each left expression has a reduct independent of q, by joining with its right side. Projecting the second lambda, B(q) has such a reduct too. Thus B(F q) ≡ B(q), and (1) gives the following conversion in the open context.

    B(q) ≡ g T(q) (λd:e.B(q)) .                               (2)

### From an erasable parameter to a missing one

We still need literal absence. The following part is raw. By (2) and standardization, B(q) evaluates to g D₁(q) f₁(q) with f₁(q) ≡ λd:e.B(q). After supplying F q this must be the exact head of (1) by determinism. Since the substituted image is an application, f₁(q) has to be λd:e.B₁(q). Its domain reflects e and d must be unused, since substitution cannot remove any free occurrence of that d. In particular

    B₁(F q) = B(q)          and          B₁(q) ≡ B(q) .

Repeat. In detail, suppose Bᵢ(q) ≡ B(q) and Bᵢ(F q) = Bᵢ₋₁(q). The head form of Bᵢ(q) is headed by g by (2), and the second operand converts to λd:e.B(q). Its image after supplying F q is the second operand of the head form of Bᵢ₋₁(q), namely λd:e.Bᵢ(q). Thus the same reflection yields Bᵢ₊₁(F q) = Bᵢ(q) and Bᵢ₊₁(q) ≡ B(q). Bound names may be changed throughout. If B(q) contained q then every Bᵢ(q) would contain q. Their sizes would strictly decrease because F q is larger than q. This is impossible. Now (1) itself shows absence of q from T(q), since head reduction cannot introduce free variables.

### The exact consequence for fixed points

By generation in (1), B has ordinary type T under the unused d and type j T (λd:e.B) before entering it. For example remove the unused variables by substituting e for d and an ordinary inhabitant of E for q, or use ordinary strengthening in ★. Uniqueness up to conversion in ★ gives

    T ≡ j T (λd:e.B).

Substitute for j the term λX:e.λu:(e → X).Eₑ(X) with

    Eₑ(X) = ΠA:e.Πa:A.(A → X) → e .

It has the required ordinary type. Close the remaining variables by ordinary substitution in context order. Every ordinarily valid declaration in ★ has an ordinary inhabitant after closing the older variables. One can use [the existing inhabitant of ΠX:e.X](2026-12-15-following-an-eta-expansion.md) applied to the closed type. In particular no elimination rule or equation for g is needed. The resulting H has ordinary sort e and satisfies H ≡ Eₑ(H). This is assertion 1 of C023 in D, hence gives its assertion 3 with the directed computation. The [source distinction](../sources/README.md#explicit-cycles-and-fixed-points) matters here. Neither the existence nor the nonexistence of this fixed point is used as an established premise.

## Fifth test. Larger substitutions and a dependent obstruction

### Arbitrary ordinary endomorphisms

In the fourth test the application F q may be replaced by **any** ordinary expression C(q):E containing q properly. This includes a lambda. Use its iterated substitutions into itself with a fresh variable q, whose sizes grow strictly at every step. The obvious reflexive step C(q) = q is different, since there is no growth. In replay there is no need to reflect the intermediate lambda at all. Whether f itself is a lambda or z, it has a product type by generation since g D f is typed. Thus f e is typed at the required next type and its image still makes the required head contraction. In the size argument, choose the image larger than the entire last operand including its lambda, just as before. In the final descent the open fᵢ already converts to a lambda by (2). It cannot be the variable q even when C(q) is a lambda. Reflection below the binder follows once fᵢ is a lambda. This proves the extension.

The same proof covers simultaneous substitutions of finitely many qᵢ:Eᵢ with Eᵢ independent of **all** these variables. Require every image to have its original type in the full scope, and the minimum size of the iterated images to tend to infinity. Use fresh copies zᵢ of all inputs and replay all their replacements. No image can occur in either last operand at sufficiently large n. Thus both original left expressions have reducts without any qᵢ, using the same comparison. In the descent one has Bₗ[C] = Bₗ₋₁ for all l ≥ 1. Hence Bₗ[Cˡ] = B. As soon as all images under Cˡ are larger than B, no parameter can occur in Bₗ. So B is literally independent of them. No pointwise strict growth at each individual iteration is needed.

### Even two dependent parameters behave differently

Take the telescope X:e, x:X. Put B(X,x) = x and T(X,x) = X, and use the simultaneous substitution

    X := j X (λd:e.x)         x := g X (λd:e.x) .

Both images are normal and each has the required type at the successive specialized declaration. This is an ordinary and an R supply into the same context. The instance of B **already is** g T (λd:e.B), and the sizes of both images under iteration tend to infinity. Both B and T retain their parameters. Using fresh copies Z:e, z:Z would require typing the second image at Z itself, which is impossible by generation. Thus dependence defeats even the literal conclusion, without any issue about precision of beta estimates.

This gives ordinary inputs with arbitrarily many steps and normal syntax throughout each finite instance. At the eventual x the head observation fails. In the finite nests all required sortings are available in R by exact substitution. None constitutes a single term with infinitely many steps.

## Sixth test. A finite period of any length

The equations in test four run backwards along repeated supplies. In a forward construction the parameters might instead advance, or all calls might come from one closed term with different bodies at each observation. There is a common test for such proposals in ★.

**If two types along the first-argument path of j are convertible, there is a closed uniformly unfolding ordinary fixed point operator in ★.** Here take an ordinarily sorted A₀, with finitely many observations

    Aᵢ ⇝ j Aᵢ₊₁ uᵢ₊₁       (0 ≤ i < n)
    Aₘ ≡ Aₙ                  (0 ≤ m < n).

Require no condition at g and no bound on n. Merely having the same infinite sequence of head names does not count as conversion.

### Why an even period also works

Use a nondependent Church pair with two different fields. For a type X put

    G(X) = ΠR:e.(X → (X → e) → R) → R .

Supply j by λX:e.λu:(e → X).G(X), and close the other declarations as in test four. The resulting H at position m is ordinarily sorted at e and

    H ≡ Gᵖ(H)         where p = n − m ≥ 1 .

All needed typings of the input fields follow by subject reduction and application generation at j. In particular in ★ each has the required sort when used as a type. This substitution uses the actual equations on types. No occurrence of u is used to extract an element of an abstract type.

For each closed X:e there are ordinary maps exhibiting both X and X → e as retracts of G(X). Write

    pair(x,f) = λR:e.λk:(X → (X → e) → R).k x f
    fst(z)    = z X (λx:X.λf:(X → e).x)
    snd(z)    = z (X → e) (λx:X.λf:(X → e).f) .

For a section at the first field fill the other by λx:X.e. For a section at the second use a closed inhabitant of X as in test four. The composites in the projection-after-section direction beta-reduce to the input, with **no reductions required in it**. This is independent pairing and does not use the impossible projection of test two.

Embed H → e as the second field of G(H), then embed G(H) and the succeeding iterates into their next pairs as first fields. Project back in reverse order. Use H ≡ Gᵖ(H) at the outside by ordinary conversion. This gives ordinary closed terms

    in  : (H → e) → H         out : H → (H → e)
    out (in a) ↠ a .

In particular there is no parity restriction on p. For a closed F:e → e let

    d = λx:H.F (out x x)         M = d (in d).

Then M:e and M ↠ F M. This gives [C023](../research/claims/C023.md) assertion 2 in D, hence its uniform operator. The projections do not assert that an R proof could change a domain in either direction by conversion.

### Consequences

* For a productive ordinary b₀ let bᵢ₊₁ be u e at its i-th observation, choosing the actual u at the head. Conversion of two bᵢ forces conversion of their corresponding types by generation at the common g shape, or by ordinary subject reduction and uniqueness. Hence the same fixed point follows. If the sizes of bᵢ are bounded along any infinite subsequence this applies by repetition. There are only finitely many free names, all drawn from b₀, with no fresh binders left outside the terms after applying to e. The same reasoning applies to sizes along the sequence of types in test one.
* For an ordinary open forward law B(q) ⇝ g T(q) (λd:e.B(F q)), suppose F has some finite orbit returning up to conversion to its initial q in an ordinary extension. Then the instantiated B has a finite period up to conversion, and the same conclusion follows. A period suffices even if no single index is fixed. In particular precomposing functions E → D with a fixed endomorphism of E admits a fixed input, the function constantly returning any inhabitant of D, for ordinary types E,D in ★. This last argument requires a constant codomain.
* The path test in this section alone has a converse. If C023 assertion 3 holds, in context j,g take Z e applied to λX:e.j X (λd:e.O X), with O:ΠX:e.X as above. Its type is e. The fixed point equation gives a reduct headed by j whose first argument is the initial term again. By head factorization the first argument at weak head is convertible to it. Thus period one holds. This example asks for no computation of O. It gives no productive chain of g calls and no failure of EP.

## Focused kernel check of the projection obstruction

Local base `e3c79ffae4c33554de8bca237af1011d484198ff`. In `formal` use Lean 4.33.1 with one thread and `lake env lean --stdin`. Take the [existing replay check](2026-12-15-equality-at-a-head-display.md#can-the-simulated-head-run-keep-the-exact-original-assignment) from `import FrontierResearch.PredicateHead` up to but excluding `#print axioms fresh`, and append the following. The check passed with propext and Quot.sound. Here i denotes the projected variable and k its declared type variable. A renaming that fixes T but moves k witnesses their separation. In test two take i for x, k for X, T for t p and σ sending p to the code. The verified lemma assumes the head run to x. The use of confluence and standardization to obtain that run from conversion, and the choice of substitution and renaming in test two, are informal.

```lean
private theorem vstop {k : Nat} (r : Red (var k) n) : n = var k := by
  refine r.preserve (Q := fun y => y = var k) ?_ rfl
  intro m n e p
  subst m
  cases p
  rfl

theorem noRead {k : Nat} {ρ : Nat → Nat}
    (x : ∀ {j U}, Lookup Γ j U → D P Γ (σ j) U)
    (idem : ∀ j, (σ j).sub σ = σ j)
    (d : D P Γ m T) (l : Lookup Γ i (var k))
    (t : T.ren ρ = T) (u : ρ k ≠ k) :
    ¬ Head (m.sub σ) (var i) := by
  intro h
  cases view (fresh x idem d h) with
  | varAt r e =>
    cases lookupEq l r
    obtain ⟨_,p,q⟩ := e.join
    cases vstop p
    have w := q.ren ρ
    rw [t] at w
    obtain ⟨_,a,b⟩ := ((Conv.red w).symm.trans (.red q)).join
    exact u (Tm.var.inj ((vstop a).symm.trans (vstop b)))

#print axioms noRead
end FrontierResearch.HeadReplay
```

## Outcome and change of direction

The independent projection calculation rules out retrieving the packaged variable at its own projected type. A hierarchy of first arguments was forced in the **original** assignment before supplying independently typed code. A literal open repetition through growing independent substitutions must discard the parameters entirely. A convertible repeat of any positive period on the first-argument path already implies the uniform fixed point of C023. The implications are informal, with independent review of replay, the two substitutions, literal descent, the simultaneous extension and the arbitrary-period retraction. The kernel check above concerns only the projection obstruction.

Historical EP and the existence of the productive sequence are **open**. The [printed statement](../research/claims/C001.md) remains refuted. The two-parameter control does not supply an infinite sequence. No projection argument here forces a choice on every R formation of a type that is merely convertible to j T u. In particular the [two-branch display](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation) observes calls under fresh binders and uses no fixed pair j,g. The [paired-binder countertest](2026-12-14-head-test-limit.md) prevents insisting on that display in every loss.

The remaining issue for this method is how a dependent telescope can carry both a type and computing data at that type through repeated supplies. Can one instead **derive** such a pair uniformly by translating a single ordinary judgment, passing the extra data on variables explicitly and generating them at product formation? The ordinary application rule then needs exactly the dependence through the returned type that a separate code for each input would omit.
