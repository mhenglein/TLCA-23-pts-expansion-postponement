# Shared inputs to two R derivations

13 December 2026, issue #82. Route before implementation. Replace the global
exact map by convertible assignments. Trace exact demands backwards through
function children from lambda bodies, including those in annotations.
Join argument types independently. Combine two such proofs by one environment,
checking literal subject and directed result alignment. Test necessity on
a one-variable change with a lambda. Investigate whether the codomain of
an exposed product supplies such a second proof.

## Exact target

Fix any P, Γ ⊢R W:p and Γ ⊢R U:q. Put Δ = Γ,x:U,f:W with fresh x,f.
For **each** s the following are equivalent.

1. Some C has Δ ⊢R f x:C and Δ ⊢R C:s.
2. W ↠ Πx:A.B, U ↠ A and Γ,x:U ⊢R B:s for some A,B.

By the public [extract lemma](../formal/FrontierResearch/CompatibleSubstitutions/Exposure.lean#L37-L57), each C in (1) is literally the weakening of a B in (2), modulo
bound names. A need not be sorted by R. In particular the context in (2)
uses U. Switching it silently to A loses the question.

**Proof.** Invert the application through weakening and trailing reductions.
By variable inversion the twice weakened W reduces to a product and the
twice weakened U reduces to its domain. Neither fresh index can appear in
either reduct. Precisely, renaming down twice then up twice fixes both
starts, hence both ends by [Thin.through](../formal/FrontierResearch/Thin.lean).
Lowering gives W ↠ Πx:A.Y and U ↠ A. Substituting the variable x into
the lifted body gives exactly Y weakened past f. This reduces to C. Drop
f from the sorting proof by Thin.drop using validity from U and that path.
Lower the path too, obtaining Y ↠ B. Support preservation gives C = B
weakened past f. Reduce the product body to B. Conversely reduce the two
variable assignments to that product and A, apply, then weaken the sorting
of B. [Lean extraction and equivalence](../formal/FrontierResearch/CompatibleSubstitutions/Exposure.lean)

## A sufficient test on finite proofs

A source is an R derivation with a set E of marked context variables.
Follow the function child through applications to define the head. A head
passes if it is a marked variable or any nonvariable. At each abstraction
require the **body** head to pass. Check both its body proof and the proof
forming its inferred product. At products check both proofs. Under binders
add the new variable to E. At weakening remove the newest entry from E
when following the older proof. Keep the original R evidence for introducing
a variable and for the declaration side of weakening. Those proofs need
no replay because the target environment supplies validity and images.
Check through all reductions. These are exactly the constructors of Plan.

A first attempt tested only written syntax. This missed the inferred
codomain in the abstraction rule. The second premise may itself sort a
term with lambdas. The proof below needs that branch too.

In one R-valid target Θ choose a simultaneous capture-free σ. For each
lookup i:D (D already weakened to the full source) require

- Θ ⊢R σi:H for some Dσ ↠ H,
- Θ ⊢R σi:Dσ if i is marked.

The first condition is equivalent to an assignment at a convertible type.
Join that type with Dσ and reduce the assignment. It does **not** suffice
for the second. The consIff lemma checks these conditions oldest first.
For the newest declaration substitute just the older choices in its
annotation. Empty contexts require only target validity.

**Replay theorem.** For a plan m:T the target derives mσ at a reduct of
Tσ. If the root head passes it derives mσ:Tσ. A sort admits no proper
reduction, so every sorting replays exactly.

**Proof.** Lookup is the image condition. Axioms use target validity.
Weakening composes the substitution with successor, including in the type.
Under a sorted binder A use 0 ↦ 0 and i+1 ↦ weaken(σi), in the context
extended by Aσ. The new lookup is exact and weakening preserves old image
reductions. This proves the product case by exact sorting. At abstraction
first replay formation. Invert it to sort Aσ. The lifted map now replays
the body at the exact codomain by the head check, allowing introduction.
At application the function assignment reduces from Πy:Dσ.B[↑σ] to
Πy:L.Y. Join L with the argument assignment, also below Dσ. Reduce only
the domain and the argument type to the join. The result Y[aσ/y] is below
(B[a/y])σ. If the head passes, use the exact function type and reduce
only its domain to the argument assignment. This keeps the result exact
even when the argument head fails. At a final reduction join the two
paths out of the substituted old type, or use the given path directly
for an exact head. All paths use full compatible β, including annotations.
Only untyped confluence and substitution are used here. No R subject
reduction, normalization, functionality or product completion is assumed.

**Two proofs.** Take plans m:T and n:s in possibly different contexts.
Replay into the very same Θ with σ,τ. Require literal mσ = f x, a passing
head of m and Tσ ↠ nτ. Then C = nτ works by reducing the first assignment
and replaying the second sorting. If a parameter is shared, both choices
must be identical after the specified actions. The Lean lemma glue needs
only the final alignment, so it also works without any shared parameters.
With a failing first head one can instead check a directed path from the
actual inferred output. Joining two types alone cannot move a sorting
proof along a subject reduction.

**Application to (2).** Suppose W ↠ Πx:A.Y, U ≡ A, Y ↠ B and X ≡ U.
It suffices to have a sorting plan for B under Γ,x:X with all of Γ
marked and x unmarked. The identity images into Γ,x:U pass by joining
X and U. Replay gives B:s there. Join A and U independently and reduce
only the exposed domain to that join and Y to B. This proves (2).
[Lean replay, glue, change and pair](../formal/FrontierResearch/CompatibleSubstitutions/Replay.lean)
This checks one finite proof. [C043](../research/claims/C043.md) instead
imposes stability over all future lists and contexts. No implication
between the two hypotheses is needed.

## What the two-sided word test supplies

Use [C279](https://github.com/mhenglein/TLCA-12-typability-hierarchy/blob/2d71038914d37ff7b856f82646428cce766392b6/research/claims/C279.md)
only for its word lemma. Here is the ordinary transfer with its extra
assumptions. Use a finite acyclic supplier graph. Every shared use is a
slot, including uses in annotations. For edge e from u to v write a,b
for its giving and taking words. Interpret words as a **right action**
on terms in one ambient context, e.g. simultaneous endosubstitutions
composed by substitution on their images. Require independent letters to
commute literally on all terms, with capture-free lifts under binders.
Local port terms M,N must already satisfy M·a = N·b. One occurrence
of a repeated port cannot be assigned a different N.

On each dependent pair including equal letters, compare projected a
with the stored supplier word by prefix. Prepend projected b to the
supplier suffix left after dropping |projected a| letters. At a vertex
require these blocks to form a prefix chain and store the longest, or
empty at a source. DualSync.synchronize and OffsetJoin.leastList give
words s and residuals w,z per slot with

    s(v) ~ b w       a w ~ s(u) z

where ~ permits independent swaps. Consequently N·s(v) = M·s(u)z
by applying w to the literal port equality. This is an equality **with
a residual**. For one shared image require the resulting terms for that
identifier to agree across all uses, including residuals. For example
it suffices that each z fix M·s(u) when that is the chosen image.
This last check may use literal equality even for different words.
Unlisted parameters still need images. DualRoute.Literal checks all
ports in its own setting. We do not import its Fω typing conclusions.

For fixed resulting images this gives a precise finite compatibility
test for the replay method. Identify repeated parameters, place all
older dependencies before clients (or check a completed assignment
directly), and apply consIff at every declaration in every context.
Existence of a common assignment for these image conditions is equivalent
to making choices that pass every such check with one term per identifier.
Forward, restrict a witness to each prefix. Backward, induct on each
telescope using consIff with those same choices. Then check the two root
conditions above. Prefix success alone never proves these typing facts.
No decision procedure for finding terms or β paths is asserted. Failure
of the word test need not rule out equality for a particular action,
e.g. two incomparable letters can both act as identity.

## Attempts to break the transfer

- **Seven sorts, C050.** Let T = Πz:c.c. Both c and T have sort p.
  In x:c,y:T the two ports demanding types c and T are separately
  inhabited. Give both empty words and require one shared image. Even
  allowing a different target context and unmarked images, no term can
  serve. A reduct of T is a product, whereas c only reduces to c.
  R soundness and SortPaths.commonDomain force every other assignment
  of that same term to reduce to a product, impossible for c. This is
  minimal in number of individually satisfiable demands on a single
  shared parameter, including zero word length. The local words can
  just identify the one raw parameter with itself. The two typing
  demands are separate from that equality. This is a constructed fork
  in the table, not a proof that C050 generates that fork. As a positive
  control take W = Πz:d.T and U = d. Formation uses T:q, but the result
  can be sorted at p despite the absence of an (o,p,_) rule.
- **Five sorts, C048.** W = Πz:a.a and U = a pass at o. Separately
  y:a,x:y has x:y but cannot give x the expanded type (λz:a.z)y.
  Thus an unmarked image really can be weaker than an exact one.
- **C032.** With the names of [section 1](../research/claims/C032.md),
  W ↠ W′ gives identity images with g unmarked. The original lambda
  λd:e.g v has a nonvariable root but its body has head g. Dropping
  the body check everywhere would give exact T in the changed context.
  ContextTest.initial and notExact contradict that. U works there and
  T remains sorted. This refutes unrestricted exact replay, not inference
  at a reduct.
- **★:★ with the product rule.** A = (λw:★.★)★, U = ★, W = Πz:A.z.
  Under z:A reduce the lookup type to ★. The resulting plan passes even
  though x:★ cannot be assigned A. In the required context f x:x and
  x:★ work. No change of the declaration x:★ was made.

[Lean controls](../formal/FrontierResearch/CompatibleSubstitutions/Controls.lean).
The graph interpretation and minimality argument are ordinary proofs.

## Remaining question

In every specification, given W and U as above and any exposure
W ↠ Πx:D.Y with U ↠ D, must there be **some** exposure in (2) at
some sort? Application inversion and lowering give the input exposure
from any R call, and conversely it types the call. Thus this is exactly
the universal [C019](../research/claims/C019.md) obligation. It neither
prescribes Y nor asks to preserve the input assignment. A next case is
a sorting proof with just one abstraction whose body starts with x,
where that call's inferred codomain must change. Can one re-form its
product after that change or choose another exposed body? The word
obstruction alone says nothing against historical EP or [C028](../research/claims/C028.md).

## Follow-up route, 13 December 2026

Use a fresh k to place the single abstraction in k (λd:e.x a).
Change the declaration X of x by one step to U, and the assigned
codomain T of x a by one step to V. Test the case where T fails.
Recover a reduct of the lambda by inverting any sorted result.
Use C032 to test the strength of this request. For the positive
case replay the body of the redex inside the changed codomain.

### Result for one abstraction headed by x

Work in any specification with e:e and (p,e,e) for every p. In Γ let
X, U = Πz:A.B and T each have R sort e. Let a be a term from Γ.
Write V = B[a/z]. Assume

    X ↠ U              T ↠ V
    Γ,x:X ⊢R x a:T     Γ,x:U ⊢R x a:V.

Add k:K before x. All names added here are fresh. Define

    K = (Πd:e.T) → e
    M = k (λd:e.x a)
    W = Πx:X.M .

Then Γ,k:K sorts W and U at e. The old result T sorts the product
Πd:e.T and hence types the argument of k. Reducing the assigned domain
of f:W from X to U already types f x in Γ,k:K,x:U,f:W.

**Theorem.** These three conditions are equivalent.

1. Some product reduct Πx:D.Y of W has U ↠ D and Γ,k:K,x:U ⊢R Y:s
   for some s.
2. Some V ↠ E has Γ ⊢R Πd:e.E : t for some t.
3. Γ,k:K,x:U ⊢R M:e.

Thus whenever any product works, **Πx:U.M works**. No reduction of a
or of the lambda is needed. This is conditional. The hypotheses alone
are not known to give (2).

**1 implies 2.** The variable k stays at the head of Y. Invert its
application to type a reduct of the lambda. Substitute λl:(Πd:e.T).e
for k, lifting past x:U. The substitution undoes the extra weakening of
the source lambda. Invert the resulting lambda typing. Its introduction
sorts a product Πd:e.F, possibly with F depending on d. Substitute e
for d in both the body assignment and the sorting of F. We have a
reduct of x a typed at F[e/d] in Γ,x:U and that type is R-sorted.

Every such assignment reduces from V weakened past x. Indeed the reduct
is x a′ with a ↠ a′. Variable inversion forces the exposed product to
reduce from U. Reduce the copies of a in B[a/z], then the codomain,
then follow any trailing reductions. Drop x by Thin.drop on this path.
The lowered path is V ↠ E. Drop x also from the sorting of e using its
constant subject. Reuse the exact two input sorts and rule from the
introduction product to form Πd:e.E in Γ. No uniqueness of sorts is used.

**2 implies 3.** Reduce the assignment of the original x a from V to E.
Weaken under d, then abstract using the sorted product from (2). Reduce
the domain of k's assigned product using T ↠ V ↠ E. Apply to the
unchanged lambda. **3 implies 1** by reducing just the domain of W.
[Lean construction and extraction](../formal/FrontierResearch/CompatibleSubstitutions/OneHead.lean)
and [fixed body](../formal/FrontierResearch/CompatibleSubstitutions/FixedBody.lean).

### When a real change is compulsory

Restrict to the countable Ω of [C024](../research/claims/C024.md), e
its distinguished sort. Require one compatible step X → U and one step
T → V (formally on the weakenings of T and V). Require also that
Γ,x:U cannot derive x a:T by R. Even on these inputs, always obtaining
(1), or equivalently (3), is equivalent to universal historical EP.

Forward from EP, apply Pair.necessary to the call constructed above and
exactPair to its sorted answer. Conversely use the direct-call test of
[C029](../research/claims/C029.md). Invert its input to obtain

    Γ,z:A ⊢R b:D     Γ ⊢R Πz:A.D : p     Γ ⊢R a:L     A ↠ L.

Extend by h:Πz:A.Πy:D.e. In this extended prefix take F = λz:A.b and

    X = Πz:A.h z (F z)      U = Πz:A.h z b
    T = h a (F a)           V = h a b[a/z].

These are the [C032](../research/claims/C032.md) declarations. Both
steps contract one redex. The two declarations and T are R-sorted at e.
Reduce the assigned domains of h, F and x independently to L to get
the call premises. V is exactly the instantiated body of U. If x a:T
still works, abstract immediately at Πd:e.T. Otherwise (1) and the
first inversion above recover a typable reduct of λd:e.x a. In either
case C032's decode gives a typable reduct of b[a/z] in the original Γ.
Indeed the sorted assignment to a reduct of x a reduces from V, so
inverting the two applications headed by h types a reduct of b[a/z].
Strengthening removes x and h. This discharges C029. The Lean proof
uses classical case distinction for the old assignment.

This is one distinguished lambda dependent on x. The arbitrary argument
a may contain lambdas from the prefix. Neither the equivalence nor the
proof asserts hardness when a must be a variable. Replacing a by a fresh
variable of type L is unjustified in general because L may lack an R sort.

### A positive subcase with forced change

For the displayed encoding, suppose the proof of b:D admits a Plan
with only z unmarked. The substitution z ↦ a meets its image condition
by A ↠ L. Replay gives b[a/z]:J with D[a/z] ↠ J. The function h a
already has assigned type Πy:D[a/z].e. Reduce only its domain to J.
Thus V:e in R, so (2) holds with E = V. This works without an R sort
for L or D[a/z]. See plug and taggedRepair in FixedBody.

[Strict example](../formal/FrontierResearch/CompatibleSubstitutions/OneHeadTest.lean).
Take A = (λw:e.e)e, D = e, b = z and a = v with v:e. The inner plan
is lookup followed by A ↠ e. In the changed context x v has only the
normal result h v v, so h v (F v) is impossible. Nevertheless the
product Πx:U.k (λd:e.x v) works. Here the body literally has just one
lambda. Both k and h remain in the prefix, and the original x:U is used.

**Next gap.** For the general encoded call, can one get a sortable
Πd:e.E below V when the proof of b:D itself needs an abstraction
headed by z? The outer repair reduces this to a question about the
inner substitution. Iterating it needs an actual decreasing measure.
The new proof can introduce larger annotations and no such descent
has been established.

## Nested parameter head, 13 December 2026

Route before implementation. Set the inner body to λy:e.z y.
Use a rigid argument g c of assigned type Πy:e.B[c], where the
declaration of g returns a product. Read a sorted reduct of the tag
back through lambda inversion and instantiation. Try to prove an exact
test over the shorter prefix and use the preceding one-head reduction.
Test strict positive cases, including dependent codomains.

Additional route. Test whether the same inner checker can be applied
again without knowing the desired sorting. Track the number of declarations
in the prefix in both directions and check strictness at each level.

### A second lambda and an exact smaller obligation

Here is the checked case. The inner abstraction is **λy:e.z y**. It
fails the old head check when z is the substitution parameter. We can
still take the requested reduct E to be V itself whenever any E works
in the following family.

Write Rₑ(C) for Πy:e.C with y fresh, and S(Γ,C) for

    ∃ D s, C ↠ D and Γ ⊢R Rₑ(D):s.

This notation abbreviates a product, not a typing relation. Use e:e
and rules (p,e,e) for every p. A layer consists of

    Γ ⊢R G:e,     G = Πu:A.Rₑ(B)       (B may depend on u)
    Γ ⊢R T:e,     Γ ⊢R c:L,     A ↠ L
    T → B[c/u] = C,              C does not reduce back to T.

The one step is formally on the weakenings, as in the previous result.
Let g:G be fresh. Put a = g c. Extend again by a fresh h:H where
H = Rₑ(T) → Rₑ(T) → e. In Δ = Γ,g:G,h:H put

    V = h a (λy:e.a y).

**Theorem.** S(Δ,V), S(Γ,C) and Δ ⊢R V:e are equivalent. In particular
the product sorting asked for is Δ ⊢R Πd:e.V:e whenever the smaller
obligation holds. This drops exactly two declarations. No sorting
premise for L, C or Rₑ(C) has been smuggled into the input.

**Construction.** Reduce the assigned domain of g to L to obtain
a:Rₑ(C). If C ↠ D and Rₑ(D):s in Γ, reduce the type of a to Rₑ(D).
Apply a to a fresh y:e. Abstract using the sorting at s. Both a and
λy:e.a y now have type Rₑ(D). Reduce both domains of h using T ↠ C ↠ D
and apply twice. This sorts the original V at e and forms Πd:e.V.
The rule for the product Rₑ(D) need not return e.

**Extraction.** Start with any sorted Πd:e.E for V ↠ E. Invert
formation and strengthen away d. Because h is a variable, E still has
two arguments. They can have reduced independently. Invert the final
application, then drop h by strengthening on the reduction from the
weakened lambda. In Γ,g:G some reduct of λy:e.(g c) y is typable.
Invert abstraction to get a body assignment F and its introduction
product Πy:e.F with the actual rule and input sorts. Substitute e for y
both in the body proof and in the sorting of F. The body is now a
reduct of (g c) e.

Every reduct of g c is g c′ and **every** assignment to it reduces
from Rₑ(C). This follows by variable inversion on g, reduction of
products by components, reduction of c in all copies inside B, and
the trailing assignment reductions. Thus the assignment to the last
application reduces from C. The substituted F is one such assignment.
Form a nondependent product over e using that sorting and the original
rule. Drop g using the reduction path from the weakened Rₑ(C).
The result is S(Γ,C). The same inversion shows a cannot keep the old
type Rₑ(T), since that would force C ↠ T.

[Lean inversion and universal reduction](../formal/FrontierResearch/CompatibleSubstitutions/Nested.lean)
and [layer equivalence](../formal/FrontierResearch/CompatibleSubstitutions/NestedDescent.lean).
The general inversion lemma readEta explicitly requires the statement
about **all** assignments to **all** reducts. topG proves it here.
A single chosen typing of an arbitrary argument would not establish it.

### Where descent ends

There are three checked ways to close the smaller obligation.

1. C reaches a lambda-free term, including in annotations. Ordinary
   subject reduction from T:e sorts it. Bare.restore recovers that
   sorting in R, so we can form the arrow.
2. Reduce B to Y and c to v independently. For some X let Γ,u:X
   admit a sorting plan Y:e with u unmarked and let Γ assign v a
   reduct of X in R. Plugging into the plan sorts Y[v/u] exactly.
3. For such reductions, an ordinary R proof of Y:e under u:X and
   an exact R assignment v:X suffice by typed substitution. No plan
   is needed.

In 2 and 3 the reduction of C to Y[v/u] follows by reducing copies
of c and substituting in the path from B. All reductions are compatible
β, also under binders. The chosen X need not be A.

If C reduces to a further instance h′ a′ (λy:e.a′ y) in a context
ending in the matching declarations g′,h′, use that layer's shorter
obligation. The measure is context length. Every such step subtracts
two. For a nonempty leading reduction this is a sufficient step only.
An R sorting of some other reduct need not survive the join. Exact
layers without that leading reduction give equivalence both ways.

Conversely, any layer can be extended to an arbitrarily long finite
sequence of exact layers, even without a solution at the bottom.
In the extended context Δ above take

    A′ = Rₑ(T)                 c′ = a
    B′ = h z (λy:e.z y)       under z:A′
    T′ = h a ((λz:A′.λy:e.z y) a).

The two domains of h accept z and its abstraction at A′, so B′:e.
Consequently G′ = Πz:A′.Rₑ(B′) has sort e. At the old call use
a:Rₑ(C) by reducing the assigned domains of h and the outer function.
Thus T′:e. One contraction gives B′[a/z] = V. No reverse reduction
exists because the last argument now has lambda head, whereas the
old one is an application. This constructs the next strict input.
By induction n extensions add 2n declarations and preserve the truth
of the bottom obligation. This gives no infinite descent in one finite
context. [Lean construction and invariant](../formal/FrontierResearch/CompatibleSubstitutions/Tower.lean)

**Strict control.** In Ω start with v:e. Let A = (λw:e.e)e, B = u,
c = v, T = (λw:e.w)v. Then C = v. In this example the inner call
is between variables. Its old arrow is impossible, yet the lambda-free
bottom closes the case. A second checked example builds on this first
one by taking A′ = e, B′ constant at the first V, c′ = e and
T′ = (λw:e.V)e. Both old assignments are impossible and both original
tags are sorted. This second example tests descent separately from
the general construction above. [Lean controls](../formal/FrontierResearch/CompatibleSubstitutions/NestedTest.lean)

### What remains universal

In Ω, S(Δ,V) for all these layers is equivalent to universal historical
EP. If EP holds, use ordinary reduction T → C followed by EP at the
sort to obtain C:e in R. Conversely take an input to OneHead.Test.
Write its U as Πu:A.B and rename its argument c. Inverting U:e in Ω
forces B:e under u:A. This gives G:e. Invert the new call and remove
its fresh head variable to obtain c:L for A ↠ L. The old impossible
assignment rules out B[c/u] ↠ T. The remaining step is already a
premise. Extraction above therefore gives S(Γ,B[c/u]), which suffices
by OneHead.keep. The earlier universal equivalence finishes the proof.
This uses arbitrary c. It proves no hardness for variable c alone.

The theorem lastCriterion reduces the universal question to layers
where **none** of the three closures holds and no reduct of C fits a
further layer with those last two declarations. Existence of a step is
used classically. This is not a decision procedure or a proof that all
layers close. The next question is whether a terminal layer like that
can lack every sortable Rₑ(D) for C ↠ D. In particular, the measured
descent does not apply to an arbitrary inner abstraction λy:D.z w.

### Positive result for a dependent inner abstraction

There is also a direct way to close a case with **λy:D.z w**, without
requiring w = y or using the two-declaration descent. Here z has type
A = Πt:M.N. Both D and w may use z, and w may use y. Write D′, w′
and J′ for the results of substituting a for z, under y where necessary.
Use the same rule assumptions on e as above. Assume the following.

- Γ assigns a the product Πt:X.Y by R, where M ↠ X and N ↠ Y.
- Under z:A there is a plan for D:p, marking Γ only. Under y:D
  as well there is a plan for w:M, marking Γ and y only. Here M
  is weakened past both z and y. The old R proof assigns z w:J.
- In Γ,y:D′ choose Z convertible to X weakened past y. In Γ,y:D′,t:Z
  there is a plan sorting Y at q, with t unmarked and the older
  variables marked. The weakening of Y inserts y **below t**.
  Some rule has inputs p,q.
- Γ assigns h the type Πz:A.Πl:(Πy:D.J).e by R.

Then **E = V** works for V = h a (λy:D′.a w′). More precisely,
Γ ⊢R Πd:e.V:e. These are sufficient conditions only. In particular,
the plan for w is at M itself, not merely a proper reduct of M.

**Proof.** Replay D at p by sending z to a. Under y:D′, replay w at
a reduct of M. Join that result with X, then join again with Z. The
assignment of w′ reduces to this final domain. So does the domain of
a's product. Apply a to obtain a w′:Y[w′/t]. Plug w′ into the plan
for Y to sort Y[w′/t] at q. The rule on p,q introduces the lambda
at Πy:D′.Y[w′/t]. No formation of the final joined domain is needed.

Why can h accept this changed product? By inversion of z w:J, the
type J reduces **from** N[w/t]. This remains true through the lifted
substitution for z. Thus J′ and Y[w′/t] both reduce from N[w′/t].
Join them. Reduce the lambda's **assignment** and the expected domain
of h a to the same product over D′. Apply and form the requested
arrow. Neither proof needs to sort the join. This last point avoids
assuming that R preserves sorting when a subject reduces.
[Lean inner, align and sorted](../formal/FrontierResearch/CompatibleSubstitutions/Dependent.lean)
