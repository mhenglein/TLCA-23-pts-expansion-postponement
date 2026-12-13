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
