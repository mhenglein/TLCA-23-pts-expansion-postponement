# Historical expansion postponement fails at a closed product

16 December 2026 · [Independent review scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7756956016) · [Replay scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7757002202) · [Exact problem](../research/problem.md)

**Negative answer for the traditional rules.** In the PTS with e:e and the single rule (e,e,e), there is a closed product M with

    ⊢D M:e                 M ↠ m    ⇒    ∀ T,  ¬ (⊢R m:T).

Taking m = M rules out both choices in the [historical Final judgment](../formal/FrontierResearch/Rules.lean#L78-L94). A last expansion still needs a reduction-only assignment for the same subject. Here there is none. The result is independent of the [earlier printed-rule counterexample](../research/claims/C001.md), where a historical last expansion works.

Lean 4.33.1 checked this statement and **¬ EP** by stdin with just `propext` and `Quot.sound`. [Run the check](#replay). The integration replay against the main library reproduced both hashes below and all seven axiom reports. The proof runs separately from the general research checks.

## Provenance and scope

The construction is due to the [paired-return proposal on #137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7756793530), [§§113–115 at d41ae9e](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/d41ae9ee386f8871cbbf879b5440ee9317ca9a0a/notes/overnight-identity-r2.md#113-a-candidate-counterexample-in-the-one-sort-system). It adapts the [indexed loop used in C018](../research/claims/C018.md#a-loop-with-a-visible-identity). We independently reconstructed the terms and checked a different exclusion proof. We use the closure of F₁ reached from the closure of T₀, as in the [first review](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7757002202) and the author's [separate §117 check](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7757127500). The proof below uses the whole sequence through an invariant on four parameters. It does not use the author's run lemma, the criterion tracking three positions, the proposed ten-step example, or the upper-class calculation.

The decisive premise is the ordinary product formation **in the same judgment as the abstraction**. Compare [Poll, Definitions 1 and 3 and Problem 5](https://kar.kent.ac.uk/21695/1/expansion_postponement_for_normalising_poll.pdf#page=4). The one-sort table is injective. The [TLCA attribution](https://tlca.di.unito.it/opltlca/opltlcasu30.html) needs the distinction that [Barthe, Figure 3 and Proposition 24](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7F96FF1C8E04E3C4932AA574FFBD219A/S0956796899003573a.pdf/div-class-title-type-checking-injective-pure-type-systems-div.pdf#page=12) use classification-based abstraction. Our smaller proof of product formation would be absent with that rule. There is no system-wide normalization hypothesis here. See [rule and source comparisons](../sources/README.md#which-way-does-the-arrow-go). A further targeted search for the unrestricted question and a counterexample did not establish priority. No external result enters the check.

## The two sides of the construction

Write

    F(T,b) = Πk:((e → T) → e). k (λt:e.b).

The names k,t are fresh. The [finite declarations and terms](../experiments/paired-return-independent/syntax.py) use de Bruijn indices, most recent variable first. In named notation there are two six-binder telescopes L and J, with respective bodies B,N. Each is used twice.

    C = λ L.B      Cᵀ = Π L.B      H = λ J.N      Hᵀ = Π J.N
    Γ = d:Cᵀ, l:Hᵀ

In particular Cᵀ is the type **declared for d**. The program C computes types. It is not assigned Cᵀ. Likewise for H and l. For a list after a term use successive application. The two raw operations + and S have the form

    m ↦ λx:A.λy:B. m u v

with fresh x,y. The actual annotations and inputs are different in the two operations. Both feed two arguments to m and leave the remaining list intact. For + the arguments are the shifted pair dx,d′xz. For S they are p⁺,q⁺. The generator supplies their literal syntax and all dependencies from [§114](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/d41ae9ee386f8871cbbf879b5440ee9317ca9a0a/notes/overnight-identity-r2.md#114-the-two-finite-declarations).

Only the last four variables appear free in each terminal body. Here are those bodies after supplying those four.

    Left(h,l,c,d)  = F(h Ω Ω₁ h⁺ l⁺ c d, l Ω Ω₁ h⁺ l⁺ c d)
    Right(y,r,c,d) = F(c Δ Δ₁ y r (S c) (S d), d Δ Δ₁ y r (S c) (S d))

Thus B gives Left and N gives Right. Ω,Ω₁,Δ,Δ₁ are closed terms. The **positive** seed and witness are

    M₀ = Πd:Cᵀ.Πl:Hᵀ. C Δ Δ₁ H l (S C) (S d)
    M  = Πd:Cᵀ.Πl:Hᵀ. Left(H,l,S C,S d).

Six contractions under the two products give M₀ ↠ M. The [positive generator](../experiments/paired-return-independent/positive.py) supplies a Lean derivation of ⊢R M₀:e. It checks the actual inferred codomain at abstraction. At application it exposes a product and reduces only its domain and the argument assignment to their common value. Each lookup, renaming, substitution and reduction used has a proof. Sharing the syntax and proofs avoids expanding millions of nodes. [Soundness and ordinary subject reduction](../formal/FrontierResearch/Subject.lean#L127-L139) give ⊢D M:e. Subject reduction for R is never used.

### Why no R derivation can end here

[Track](../experiments/paired-return-independent/negative.md#a-bound-stable-under-reducing-the-subject) follows a term through operators and lambda bodies to one older variable i. Its bound starts at X, above the variable's declaration in the reduction order. Build Πx:A.Y when wrapping a body with bound Y in λx:A. At an application with bound Πx:A.Y on the operator, return Y[a/x] for the literal operand a. Require that product literally. No argument typing is assumed in this relation.

Two facts explain the direction of the bound.

1. A substitution sending i to a variable and otherwise arbitrary preserves tracking, with substitution also acting on X. Under a lambda the distinguished index shifts past it. At a beta redex the tracked body can therefore receive the raw operand. Its new bound is exactly the one calculated for the redex. Reducing any operand changes the bound by compatible reduction, including in all substituted copies. Induction on compatible reduction gives a track for every reduct with a reduct of the old bound.
2. Every R assignment of a tracked term reduces **from** its bound. Invert lookup, abstraction and application. In the application case the actual assigned product must be below the literal product in the track. Project its codomain reduction and substitute the same operand. This proof works even for the relaxed finite trees used in the check.

Combining the facts covers every assignment of every reduct, including before or during contraction of a shift. With six leading products and terminal body reading only the last four inputs, both wrappers preserve the six-product property. The first two inputs may change arbitrarily. The kernel verifies this by simultaneous substitution, including all binder shifts.

Start at Left(H,l,S C,S d). In a Left row the body under t has operator l at the current stage. Its six-product bound ends in Right. In a Right row the corresponding operator d has a bound ending in Left. Hence the successive bounds for the bodies are exactly the next products in

    Left(h,l,c,d)       ↦ Right(h⁺,l⁺,c,d)
    Right(y,r,c,d)      ↦ Left(y,r,S c,S d).

The initial bounds use Hᵀ and Cᵀ. They still work if those declarations have reduced. Further binders merely weaken the tracking data.

Any typing of a reduct of a row would have to type k applied to a surviving lambda, since k is a variable. Inside that lambda let W be the assignment used for its body. The abstraction premise includes a proof sorting Πt:e.W. Inside this proof lies a **strictly smaller** proof sorting W. But W is a reduct of the next row by the two facts. This is impossible by induction on proof size, simultaneously for every stage and every extra context needed. The [finite tree argument](../experiments/paired-return-independent/negative.md#strict-descent) allows arbitrary assignments on products and sorts and drops the domain proof on products. Every R proof still gives such a tree. Inverting the outer closing products now gives the claimed exclusion for all reducts of M.

This explains the difference from [C018](../research/claims/C018.md). An infinite sequence of possible returns alone did not force any proof to follow it. Here the declared variables force **every** body assignment down to the next product. The program supplies an ordinary typing before that demand is made.

## Replay

The [driver](../experiments/paired-return-independent/replay.py) reads [six proof blocks](../experiments/paired-return-independent/negative.md) and generates plain Lean declarations for syntax and positive proofs. It sends everything to one Lean process and checks the axiom reports. From the repository root, with the pinned Lean on PATH, run

```sh
export LEAN_NUM_THREADS=1
python3.12 -B experiments/paired-return-independent/replay.py
```

By default the driver compiles the ten existing imported sources into a fresh temporary directory, sets LEAN_PATH to that directory and removes it afterwards. No prior Lake build is required. Use `--negative` for the shorter check of the concrete universal exclusion and the conditional implication from the seed typing. Use `--cached` only to substitute existing Lake imports. The axiom check expects the report format of the pinned toolchain.

### Evidence

**Current replay.** The [shortened certificate](../reviews/paired-return-simplification.md) uses 1,402,841 bytes of Lean stdin, SHA-256 `32a0b7a5d9f09bc9cad84d8b06f32b82e3f014c767b802b1d895a9d47bc4e820`. The ten import sources still hash to `74f5f241bef4e33fee03d70d137c607ca7a3495c9f708b6f5d85ae2fbbdf1a7f`. The checked statements below are unchanged.

**[Original replay](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/ae84370e6325ee8a3839ac13d66cf969cb822cd1).**

Tested over local base `9f4e57067c477018ef79def65ec4821df9dd4730` with Python 3.12.4 and Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The default fresh test took about 50 seconds in one run, peak resident size about 4.4 GB. The ten imported sources, pin and problem statement matched [main at f06691b5](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/f06691b5d62729577d035c0a941127c3d1af80c0). The driver lists the import order. The initial attempt to evaluate the existing direct certificate checker on the expanded seed timed out. The replacement generates explicit proofs and uses no native decision rule.

* Full Lean stdin, 1,576,524 bytes, SHA-256 `811a1d6c64ecb869efd9c0ee330604efa431b9d3cebac2a3d19c1c200de13fd0`.
* Imported Lean sources concatenated in order, SHA-256 `74f5f241bef4e33fee03d70d137c607ca7a3495c9f708b6f5d85ae2fbbdf1a7f`.
* Earlier combined check with cached imports, [f328ffd2](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7757236551). The fresh version narrows imports, names the binder domains and adds the quantified conclusion.

In `FrontierResearch.Paired`, P is [Delay.P](../formal/FrontierResearch/Delay.lean#L22-L23) and e is the sole sort. The following statements checked together.

    SeedProof.checked : R P [] seedClosed e
    typedSeed         : D P [] seedClosed e
    negative          : Red counter m → ¬ R P [] m T
    noEnding          : ∀ m T, Red counter m → ¬ Final P [] m T
    closedWitness     : D P [] counter e ∧ ¬ Final P [] counter e
    refutes           : ¬ EP P
    historical        : ¬ (∀ (S : Type) (Q : Spec S), EP Q)

The variables m,T in `negative` are universal. The only axioms reported for the seed, exclusion, closed witness and both refutations are `propext` and `Quot.sound`. Two separate readings checked the original dependent shifts and the universal reduction direction. An additional review of the independent scripts checked the correspondence of the weaker tree rules to R, context growth, assignment orientation, seed typing, historical final step and import list. No hole or new axiom was found. This check is independent of the repository-wide formal build and of any search experiment.

## Consequences for the earlier tests

For **each** lower bound on context length, the implications [C088](../research/claims/C088.md#1-a-normal-call) and [C089](../research/claims/C089.md#tests) fail in ★ and in Ω⁺. Specifically, a normal call on a lambda with a normal R-sorted product can have a **normal reduct of the instantiated codomain** lacking every R sort. The instantiated codomain itself is initially R-sorted by exact substitution in that test. The normal supply test of C089 also fails, so a sorted normal expression in a normal telescope can have an admissible supply leaving **no** R-sorted reduct. These two conclusions concern different inputs.

For Five and Seven the older parameters have closed normal actuals. The arbitrarily long local suffix remains in order, with R-sorted target declarations convertible to the specialized ones. The fixed subjects can lose every R assignment. [C092](../research/claims/C092.md#the-more-restrictive-test) gives a permanent loss at some development number at least six, even with the local suffix built into the closed test. None of these implications identifies a particular first failing round, asserts failure at round six or discards the suffix.

Here is a separate Lean stdin check of these **implications** using the existing cached results. Apply it to `refutes` above. This block is outside the ten-source proof and reports `propext`, `Classical.choice` and `Quot.sound`. The additional axiom is in the dependency closure of the earlier reductions.

```lean
import FrontierResearch.ClosedReturnLong
namespace FrontierResearch.PairedConsequences
open NormalTelescope ClosedReturn
def Fails (Q : Spec S) (s : S) (lo : Nat) :=
  (¬ Good Q lo) ∧ (¬ Specializes Q s) ∧ (¬ Five Q s lo) ∧
  (¬ Seven Q s lo) ∧ LongTail Q s lo
theorem consequences (p : ¬ EP Delay.P) (lo : Nat) :
    Fails Delay.P () lo ∧ Fails system none lo := by
  have h : ¬ (∀ (I : Type) (Q : Spec I), EP Q) := fun w => p (w Unit Delay.P)
  exact ⟨⟨fun t => p ((single lo).mpr t), fun t => p (singleSpecializes.mpr t),
      fun t => p ((singleFive lo).mpr t), fun t => p ((NormalTelescope.singleSeven lo).mpr t),
      (singleLongTail lo).mp p⟩,
    ⟨fun t => h ((universal lo).mpr t), fun t => h (universalSpecializes.mpr t),
      fun t => h ((universalFive lo).mpr t), fun t => h ((NormalTelescope.universalSeven lo).mpr t),
      (universalLongTail lo).mp h⟩⟩
#print axioms consequences
end FrontierResearch.PairedConsequences
```

**Boundary.** The original historical question for arbitrary PTSs is answered negatively under the stated rules. No assertion is made about priority, different abstraction rules or a concrete upper-class certificate for the fixed identity. External review of the historical rule comparison and proof is welcome.
