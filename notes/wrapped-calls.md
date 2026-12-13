# Identity arguments and wrapped calls

13 December 2026 · TLCA-23-wrapped-calls · [Issue 61](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/61)

**Partial result.** [Q038](../research/questions/Q038.md) remains open, including the case of equal annotations. A typed infinite chain would force repeated uses of a particular kind of identity argument. With matching annotations it would also force a separate infinite sequence of such arguments in one context. For the positions in [Q036](../research/questions/Q036.md), a size bound excludes all instances of certain open expressions. The bound is independent of the sizes and reduction behaviour of the substituted terms.

These are ordinary proofs with Lean proofs linked below. The examples are proved for every stated index. There is no inference from a finite search.

## Question and plan

Start from a finite ordinary derivation Γ D W : T in **any** pure type specification. Allow multivalued axioms and product rules. Write ⇝ for zero or more weak-head steps, contracting at the root or on the left of an application only. Write →* for compatible β reduction, ≡ for conversion and I(Y) for λz:Y.z. A term is **ready** if it reaches a product by ⇝. Its first product is unique by determinism.

In each move take W ⇝ P with P a product. Choose any λh:X.b anywhere in P where b contains h a or (I(Y) h) a. Follow the indicated binder, including below other binders and in annotations. A longer call qualifies by its initial arguments. Continue at **X as written**, retaining its surrounding scope. No reduction inside P is part of the move. There is no typing premise on the move. Only the starting judgment is given. Ordinary subject reduction and generation recover a typing for each chosen annotation in its own context.

The plan was to trace the new substitution case in [C040](../research/claims/C040.md), first for Y equal to the weakening of X, then for convertible Y. Try keeping the first product of the identity annotation in the record. Test the additional induction on a typed loop and on the finite family of [C020](../research/claims/C020.md). Finally ask whether the fixed position in Q036 allows a different measure.

[Descent.lean](../formal/FrontierResearch/WrappedCalls/Descent.lean) defines `Move false` for the full question. It imposes no raw test on Y. Ordinary typing forces conversion at the occurrence. The smaller `Move true` accepts a wrapper when Xρ ⇝ Y for some variable renaming ρ with a left inverse. This covers the exact weakening with zero steps and some unequal annotations. Direct calls are identical in both relations.

## 1. What the supplying call proves

Consider (λu:L.b) I(Y), possibly followed by more arguments. At an occurrence (u h) a in b, read the types of older variables weakened to that occurrence.

1. Any ordinary type of I(Y) is convertible to Y → Y. Invert abstraction, then variable typing on z. The assigned codomain is convertible to the weakening of Y.
2. Invert the supplying application and abstraction. The product domain at application agrees up to conversion with L. Thus L ≡ Y → Y. The body has an ordinary typing **before** substitution. Extension of the context preserves this lookup and conversion.
3. At (u h) a let the product assigned to u be Πv:D.E. Variable generation and product compatibility give D ≡ Y and E ≡ the weakening of Y. Variable generation at h gives its declaration X ≡ D. Substituting h gives E[h/v] ≡ Y. The outer application requires E[h/v] convertible to a product.
4. Hence X ≡ Y and both are ready. Indeed, confluence gives a product reduct of each, and weak-head standardization gives the required paths. A weakening can be undone on a raw path by substituting for the new variable. No strengthening rule for typing is needed.

This is [Provenance.before and its premises](../formal/FrontierResearch/WrappedCalls/Provenance.lean). For a wrapper already present, invert I(Y) h for X ≡ Y. Contracting it in a **typing argument** gives a direct call by ordinary subject reduction. This proves readiness even when Y mentions h, as checked in [Occurrence.atCall and Wrap.ready](../formal/FrontierResearch/WrappedCalls/Occurrence.lean). We do not assume uniqueness of assigned types or of sorts. Readiness does not give the recursive record of a product. Convertible expressions can also have different first products.

## 2. Necessary conditions on an infinite chain

Here and below the child is the **first** argument of each relation. `Acc R W` means that descending from W by R is well founded.

* `Need Y W` means that Y is ready and, during the path of W to its first product, a step contracts (λu:L.b) I(Y), possibly on the left of further applications. The identity must be the actual argument substituted. Contracting I(Y) h supplies h.
* `May u b` means that some compatible reduct of b, possibly b itself, contains (u v) w at any depth. Keep u a variable. The arguments are arbitrary. This test may inspect reductions under binders. It adds no step to a move.
* `Active Y W` means `Need Y W` with `May u b` at the supplying contraction. The test allows uses other than the one eventually selected, including uses later erased.
* `Project Z W` is an auxiliary choice in the first product of W. It reports X for a direct call and the actual Y at its use depth for **any** wrapper. The latter may differ from the X required by Q038.
* `Blocked Y W` means `Active Y W` and failure of `Acc Project Y`.

See [Supply.lean](../formal/FrontierResearch/WrappedCalls/Supply.lean) and [Projection.lean](../formal/FrontierResearch/WrappedCalls/Projection.lean).

**Full question.** In every infinite `Move false` chain W starting with an ordinary typing, for every n there exist j ≥ n and Y with `Active Y Wⱼ`. By `Descent.arbitraryCase`, a chain with only finitely many stages that supply such an identity cannot be infinite.

**Matching annotations.** In every infinite `Move true` chain with that starting judgment, for every n some j ≥ n satisfies ¬`Acc Blocked Wⱼ`. More explicitly, there are a context Δ and a sequence F starting at Wⱼ such that for every i

* `Active Fᵢ₊₁ Fᵢ` holds,
* Δ D I(Fᵢ₊₁) : A for some A ≡ Fᵢ₊₁ → Fᵢ₊₁ and Δ D Fᵢ₊₁ : s for some sort s,
* an infinite `Project` sequence starts at Fᵢ₊₁.

Δ is a context for Wⱼ. It can include binders entered by earlier moves. A head step never enters a binder, so typing the identity argument and its domain keeps Δ fixed throughout F. The assigned types and sorts may vary. In this matching case `Chain.necessary` uses classical choice to extract the sequences from failure of accessibility. These side sequences need not be the original chain. The supply at Wⱼ need not use its selected X. [Descent.obstruction, equalCase and arbitraryCase](../formal/FrontierResearch/WrappedCalls/Descent.lean) · [Chain.necessary](../formal/FrontierResearch/WrappedCalls/Chain.lean)

## 3. Proof by conditional records

Use two tests on a source W. For the full question `Clear false W` excludes all active supplies at W. For matching annotations `Clear true W` is `Acc Blocked W`. For each mode let `Next` be a move whose **source** passes that test. We prove `Acc Next W` for every ordinarily typed W. It follows that an infinite chain of actual moves cannot have a tail passing the test throughout. Apply this at any index using the ordinary typing recovered there.

### Reflection through substitution

Head paths commute with simultaneous substitution. The same is true for a step with its supplied argument identified. In the receiving body the lifted substitution fixes the parameter. An old occurrence of (u v) w in a reduct therefore persists at the corresponding index. Thus active supplies persist under substitution.

In the exposed product, every old direct call and every old literal wrapper persists. Its reported term is substituted under the appropriate binders. By induction on `Acc Project (Wσ)` this gives `Acc Project W`. Consequently `Blocked` persists forward under substitution too. A second accessibility induction reflects `Clear true` from Wσ to W. For `Clear false` use persistence of `Active` directly. This also transports either test forward under a renaming with a left inverse, by applying reflection to the inverse. A suffix of a head path inherits the source test since every active supply on the suffix was already available on the whole path.

### The record and its transport

[Record.Safe](../formal/FrontierResearch/WrappedCalls/Record.lean) is inductive. Store a record for each immediate subterm. At λh:X.b a direct use requests X. A wrapper requests X in full mode and Y in matching mode. Here the latter record covers **all** literal wrappers, even those failing the test on ρ. Each requested Z must be ready. If Z passes `Clear`, also store a record for its first product. There is no recursive obligation across a failed test.

For simultaneous substitution assume records for the images under renamings with left inverses. When the substitution includes literal identities, assume an ordinary typing of the substituted subject. We use either of the following sufficient conditions.

* `Quiet` means no variable sent to a literal identity satisfies `May` in the source. This property passes to subterms with the lifted map and to reducts by compatibility and transitivity.
* Alternatively, every image, including under the stated renamings, satisfies `Extra`. For an image I(Y) with ready Y, this requires matching mode and a record for the first product of Y whenever Y passes its test. Other images require nothing extra.

Induct on the record. Variables use the image records. Products, applications and the two immediate parts of a lambda use the induction hypotheses. Generation supplies their typings if needed. For the additional requests at a lambda there are two cases.

1. An old request transports to the request after substitution, with the lifted map at its position. The first product transports by commutation and determinism. If the new test passes, reflection gives the old test. Apply induction to the stored product record. For `Quiet` use inheritance through the request and its head path. When typing is needed, obtain it at the new request by generation, then at its product by ordinary subject reduction.
2. A new direct call of h is impossible by freshness, as in C040. In a new (I(Y) h) a both application nodes must be old because h cannot occur in any older image. If the inner lambda was already present, its body must already have been the newest variable. A lifted substitution cannot give that variable to an older image. The remaining case is an image supplying the literal identity to (u h) a, up to weakening. This contradicts `Quiet`. Otherwise the new typed call forces readiness of Y, so `Extra` provides the required record in matching mode and excludes the case in full mode.

[Occurrence.origin](../formal/FrontierResearch/WrappedCalls/Occurrence.lean) formalizes the alternative under arbitrary further binders. [Safe.transfer, Safe.inst and Safe.silent](../formal/FrontierResearch/WrappedCalls/Record.lean) implement the induction. For a renaming there are no identity images. The same transport first proves closure under renaming. For `Extra` under an injective renaming, pull readiness back along a left inverse and use reflection and determinism.

### Head paths without circularity

Given ordinary typing and a record for W passing its test, transport the record along the given path to its first product. Iterate the head contractions. For each one, ordinary subject reduction gives the typing of the contractum. If `May` fails in the open body, use `Safe.silent`. Otherwise the only additional obligation is a literal identity argument with a ready annotation Y. This is precisely an active supply on the path.

Full mode excludes it. In matching mode induct on `Acc Blocked W`. If `Acc Project Y` holds, use a separate induction on that accessibility. Traverse the reached product by structural recursion. Every request in it is a `Project` child of Y, so its product record is available by the smaller accessibility proof. Otherwise `Blocked Y W` holds and the smaller supply induction applies to Y. Its ordinary typing and existing subterm record come from the supplied identity. In neither case do we recurse on a new typing of the substituted result. See `Record.fromProject` and `Record.head`.

Now build records by induction on ordinary derivations (`Record.ofTyping`). In abstraction each requested expression is already recorded as the domain or an annotation in the body. Section 1 and C040 supply readiness. When the test passes, apply the preceding head transport. Other rules combine records, rename, or keep the subject.

Finally descend by induction on the record of the first product. For a selection at a lambda, suppose X makes a next move with passing test. The stored report Z equals X or satisfies Xρ ⇝ Z. In the latter case the test passes at Xρ and hence at Z. The first product of Z is that of X renamed by ρ, by determinism. The selection in that product transports under the renaming, with further lifts below binders. [Descent.Pick and child](../formal/FrontierResearch/WrappedCalls/Descent.lean) allow undoing this renaming for the next selected annotation. The induction hypothesis on the smaller stored product record gives accessibility. This proves `Descent.accessible`.

The gap for general convertible annotations is specific. Transporting a record for Y along Xρ ⇝ Y uses a suffix of the **same** head computation. A common reduct does not give that suffix. Even in the matching case we have no proof that every typed term passes the recursive supply test.

## 4. A numerical bound at the positions in Q036

Allow any successive visits of the form

    W ⇝ Πr:A. Πk:Z. k (λh:X.b)     then continue at X

where b contains a direct or wrapped call of h anywhere. A, Z, the argument and the call position may vary. No test relating X and Y is needed. Count one node per Π, λ and application, zero per variable or sort, recursively including annotations. Call the result mass.

**Bound.** Suppose M has an ordinary typing, is ready and M →* N where every reduct of N equals N. In particular N may be a normal form. The root of each image of σ must be a variable, a sort or an application. Applications may be redexes and may contain arbitrary lambdas and products. There is no typing or normalization assumption on σ. Every prefix of n consecutive visits from Mσ satisfies

    4n ≤ mass(N).

[Frames.bound and noSequence](../formal/FrontierResearch/WrappedCalls/Frames.lean) · [FrameTest.impossible](../formal/FrontierResearch/WrappedCalls/FrameTest.lean)

**Proof.** Induct on n. Zero is immediate. By readiness M reaches a product before substitution. By commutation and determinism its instance is exactly the displayed product. The second Π cannot be the root of an image. Neither the application headed by k nor that k can come from an older image since k is fresh. Its argument is now at a subterm boundary, where a lambda cannot be the root of an image either. Thus the open product already has the displayed shape. The call of h pulls back as well. A new wrapper would require a literal lambda image, ruled out here. Lifting twice preserves the restriction on images. The chosen X is therefore an instance of an open annotation x. Generation and the pulled-back call give ordinary sorting and readiness of x.

By confluence the first product of M reduces to N, since N has no distinct reduct. Both products, the application headed by k and the lambda persist throughout this reduction. In particular k cannot become a lambda. Thus x reduces to a subterm N′ at the same position. Every reduct of N′ equals N′, since a change there would change N by compatible reduction. The four surrounding nodes give mass(N′) + 4 ≤ mass(N). Apply induction to x with the twice-lifted substitution. This proves the bound. The measure uses only the open source. No comparison of a substituted term with its own reduct is needed.

It follows that **no stage** of an infinite Q036 family could admit such a presentation. Apply the bound to the tail starting there. Taking σ to be the identity already excludes a stage with a normal form. More generally, a non-normalizing instance is excluded if it has the stated presentation. A stable source reduct is a substantial hypothesis. An infinite chain could evade the bound by having no such stage.

### More wrappers and other positions (ordinary proof only)

The same argument gives **2n ≤ mass(N)** under the same hypotheses on M, N and σ for the following larger class. At each first product, choose a lambda by a finite path using only the following steps. The path may

* enter either component of a product or lambda, or
* enter any argument of k a₁ … aₘ when k is bound by a binder already traversed on the path and in scope there.

No step enters an arbitrary application image. In the chosen body require a subterm c a, where c starts as h and is surrounded by any finite number of literal identities. For example (I(Y₂) (I(Y₁) h)) a qualifies. The number can be zero. Each path, argument, number of identities and annotation may change at the next move. Always continue at X, without contracting any wrapper in the move.

Pull the path back by induction, starting at the open first product. At each step the current expression is an instance of an open subterm under the lifted substitution. A product or lambda at its root cannot be a variable image, so each component is again an instance. At a spine headed by a traversed binder k, each application on the left spine contains that k. No older image could contain it, and lifted maps fix the intervening bound variables. Thus all those applications and their head k were present before substitution. Each argument is again an instance of an open subterm. In the body, the path to c a cannot enter an older image because it leads to the fresh h. The same applies to each application surrounding h. Each identity lies at the root of the function subterm of one of those applications. Consequently its lambda is old by the root restriction, and its body had to be its bound variable already. The open call therefore has the same number of wrappers. Contract them inside the ordinary typing proof to get a direct use, hence readiness of the open X. Generation gives its sorting as before.

All traversed products and lambdas persist on reduction to N. Each traversed application spine persists too because its head stays a variable. Therefore the open X again reduces to a stable subterm of N. At least the first product and the selected lambda lie outside that subterm. Induction now subtracts at least two nodes per visit. For the position of section 4 it still subtracts four, even with several wrappers. A path entering an argument of a β redex has no such guarantee. The Lean bound above uses the fixed position and zero or one wrapper.

## 5. Controls and failed strengthenings

Use ★:★ with (★,★,★). All controls below except the final variation are Lean theorems.

* **Invalid supply.** In X:★, u:X → ★ → ★, the term λh:X.(u h) ★ and, in the shorter context, I(X) both have R typings. The identity has no ordinary typing at the declaration of u. The substituted lambda has no ordinary type in X:★. This is the [C040 negative control](../formal/FrontierResearch/DemandTest.lean), checked again as `Checks.untyped`. The substitution cannot witness a typed failure.
* **Two directions of conversion.** Put B = ★ → ★ and L = I(★) B. Then L ⇝ B and L ≠ B. The closed product Πk:((B → ★) → ★). k (λh:B.(I(L) h) ★) has R sort ★. The selection passes full mode, but this call fails the renaming and head path test. Exchanging B and L in the annotations and changing k accordingly gives a typed selection passing matching mode despite inequality. See [Checks.convertible and shorter](../formal/FrontierResearch/WrappedCalls/Checks.lean).
* **Unbounded finite chains.** Let Wₙ be stage n of the finite C020 family. Each Wₙ is closed and R-sorted, ready and accessible for `Need`. Each step Wₙ₊₁ to Wₙ is a matching move passing the recursive test **and** an active supply. This gives every finite length, always descending toward the base. It gives no one input with an infinite chain. See `Checks.down`, `Checks.finiteSteps` and `FrameTest.lengths`.
* **Dropping readiness.** In X:★ the open variable X is stable with mass zero. Substituting Wₙ₊₁, an application, gives n+1 visits. This refutes the bound without open readiness, even with a closed R-sorted image. See `FrameTest.neutral`.

**Failure of the simpler supply measure.** Adapt the [indexed loop of C018](../research/claims/C018.md) using

    B = ★ → ★
    F = Πk:((B → ★) → ★). k (λh:B.(I(B) h) ★)
    G = λX:★. (λu:X → X.F) I(X).

With G in the handler, [Loop.lean](../formal/FrontierResearch/WrappedCalls/Loop.lean) constructs terms Tᵢ with a closed R-sorted seed and proves

    Tᵢ ⇝ (λu:Tᵢ₊₁ → Tᵢ₊₁.F) I(Tᵢ₊₁) ⇝ F.

Every Tᵢ₊₁ is ready. Hence `Need Tᵢ₊₁ Tᵢ` holds for all i, refuting accessibility for the unfiltered relation on typed inputs. But this receiver ignores u even in all its reducts. Also every Tᵢ is accessible for `Project`. The only actual next annotation from Tᵢ is B, which has no successor. Thus a genuine infinite sequence of identity supplies can coexist with only one actual move. This refutes the simpler induction. It neither refutes the active test nor supplies a Q038 chain.

**Allowing arbitrary lambda images** also spoils the numerical bound (ordinary argument only). In A:★, B:★, f:A → B use the fixed normal source Πr:★.Πk:((A → B) → ★).k f. Take n ≥ 1. Instantiate A by Wₙ, B by I(★) T for the closed T of the same C020 level, and f by λh:Wₙ.h ★. Both type images are applications. This is an ordinary typed substitution because Wₙ →* ★ → T and the sorted I(★) T reduces to T. Give the body h ★ type T and convert it to I(★) T. The first visit leads to Wₙ and n more visits are possible, with fixed source mass. The excluded lambda image introduced the selected binder.

## 6. Implications and next question

Use [historical EP](../research/problem.md) with the exact context, subject and type, up to bound names. Given Γ D m : A, the target is Γ R m : A, or Γ R m : B together with Γ R A : s and **A →* B**. Only ordinary subject reduction was used above.

A positive Q036 instance gives a matching Q038 chain. It must satisfy section 2 and evade the bound of section 4 at every stage. Separately it gives [Q018](../research/questions/Q018.md). For every compatible product exposure, [Head.factor](../formal/FrontierResearch/TwinStream.lean) places the exposed product below the head product. Its codomain therefore reduces from the displayed codomain, with both annotations initially the next closed stage. This gives `Follows`. The first stage is closed and R-sorted with domain ★ in its exposure. [C020](../research/claims/C020.md) then refutes historical EP for this one-sort system, and hence the universal conjecture. [Checks.consequence](../formal/FrontierResearch/WrappedCalls/Checks.lean) checks both the recursive obstruction and the conditional refutation.

Excluding even just the matching Q038 chains would exclude Q036. An arbitrary Q038 chain need not have the closedness or shape of Q036. Excluding Q036 would eliminate this route only. Neither Q018 nor EP would thereby be settled.

**Open.** Q038, Q036 and historical EP remain unresolved here. The next question is whether any ordinarily typed term can start an infinite `Blocked` sequence. Try using the pre-substitution product in section 1 to relate the open receiver to the next supplied annotation. A proof of accessibility for all typed starts would settle the matching case. A counterexample to that accessibility alone would still need actual Q038 selections.

## Reproduction

Claimed from `15baea952ea6c1efef2e6e1e8d1f87d97af02a3f`. The working branch moved to verified main `709d0ebafd00a586b90e6f0bba708c5a404ef2a6` before the first commit. The proof and scoped checker are pinned to `afdbc03d4c4bb537c338821d18ce1f751a44f8f7`. [Replay receipt](../results/wrapped-calls/replay.json) · [Checker and axiom inventory](../experiments/wrapped-calls/check.py)

Run in a clean checkout of that proof revision with Lean 4.33.1 and Python 3.12.5. Use a new output directory outside the checkout for each repository run.

    export LEAN_NUM_THREADS=1
    python3.12 experiments/wrapped-calls/check.py
    python3.12 scripts/reproduce.py --formal --output /tmp/tlca23-wrapped-reproduction

The first command after the export built the 11 scoped modules in a fresh clone, checked the exact axiom sets for 78 public theorems and replayed each module with `leanchecker`. All passed. The receipt hashes the modules and checker. The controls use proofs, with no random seeds or search cutoffs. At that revision the shared formal inventory and experiment manifest did not include these additions. The repository check is separate. Its revisions and outcomes are reported in [issue 61](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/61). The [combined verification](../reviews/wrapped-calls.md) now covers all 78 new entries.
