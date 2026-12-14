# Readback of the loop with an open body

14 December 2026 · [Proof note](../notes/2026-12-14-loop-body.md) · [Source commit](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/dc9ff9ab1002e92069bd54d07b99ceec344f3dd8) · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124)

## Mathematical scope

The new result applies to each natural index and every body cofinally R-sorted in X:★. It covers arbitrary finite reductions and permits further reductions before giving the sorting. [Body.typed](../supplements/persistent-sorting/LoopBody.lean#L412-L424) instead gives the initial R sorting from an initial R sorting of the body. No implication between the two input conditions is assumed. The corresponding multisort theorem returns the designated sort e only.

A second internal reader inspected the committed proof and the replay files separately from the runs below. The review identified no mathematical error. These were the main checks.

* The source variable of b is index 0. The initial handler puts b inside λX:★, with three more binders outside it. In the reduced handler X is replaced by the recursive call. The scope proof is used after a sorted version has been chosen. The three inner beta steps do not capture a free variable of that version.
* A change to the handler could change the result of a dependent application. The functions at issue return a type independent of the handler, even after trailing reductions. Both the initial and the partially reduced calls have separate proofs.
* [Cell.next](../supplements/persistent-sorting/LoopBody.lean#L238-L251) includes both copies of the new body. The two annotation paths come from the original normal handler and its successor. There is no assumption of normality of the new body.
* The non-lambda fact for the recursive input in [advancePlug](../supplements/persistent-sorting/LoopBody.lean#L264-L273) follows from its ordinary sorting. A general lambda substituted in function position could introduce a new redex, so the displayed development identity cannot simply be used on C092.
* The [controls](../supplements/persistent-sorting/LoopBody.lean#L426-L521) distinguish a single endless path from weak-head divergence after every finite reduction. The nested case rules out a hidden normality assumption on b. Neither is a counterexample.

## Replay

From the repository root at the proof commit, with a new output directory outside the checkout, run

```sh
bash supplements/persistent-sorting/replay-body.sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --output ../receipt-body --formal
```

* The first command passed in a clean clone with Lean 4.33.1 on arm64 macOS. The build accounted for 256 dependency jobs. The [audit](../supplements/persistent-sorting/LoopBodyAudit.lean) traversed 65 declarations of PersistentSorting, 151 of LoopCofinal, 38 of LoopSorts and 73 of LoopBody. All 327 passed. The only allowed axioms are propext, Quot.sound and Classical.choice. Among the ten printed results only the contrapositive necessary uses choice. Fresh kernel replay of LoopBody and its imports passed.
* The SHA-256 of [LoopBody.lean](../supplements/persistent-sorting/LoopBody.lean) is `6abe2e360e603c73799e50366d09c44269fd55c213238cac76c0948435ff0360`. The central check does not include these supplement modules.

* The second command also passed its gate on a separate clean checkout at dc9ff9ab with Python 3.12.5. It passed 38 tests and the central formal check, which audited 3,155 named declarations and replayed 506 local modules. The existing E001 pair diagnostic returned UNKNOWN with limit 5,000 per closure. The repository research verdict is INCONCLUSIVE.

## Cross-check against the C093 tower

The [published control](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/fdbe9c2b93e328f01f819db24cb8c1fcd7d70568/formal/FrontierResearch/DependentDomainLoop.lean) chooses X ↦ ★ → X. The proof branch predates this file. I checked the following separate snippet with the four supplement modules from dc9ff9ab against main at fdbe9c2b. The induction is required because the two recursors use different names. This strengthens the control's sorting of each named stage to cofinal sorting of each stage.

```lean
import LoopBody
import FrontierResearch.DependentDomainLoop

namespace TowerTest
open FrontierResearch Tm LoopCofinal.Body
open DependentDomain.Control (tower H)
open Loop (s arr)
open Delay (P)
open ExtraArgument.Fixed (NF)

theorem bridge (i : Nat) : tower i = loop i (arr s (var 0)) := by
  have h : H i = worker i (arr s (var 0)) := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg Loop.plus ih
  exact congrArg (Loop.call (DemandTest.C i)) h

theorem result (i : Nat) : LambdaInput.Cofinal P [] (tower i) := by
  rw [bridge]
  apply recovery
  have k : R P [s] (var 0) s := .start (.ax (t := ()) trivial)
  have n : NF (arr s (var 0)) := .pi .sort .var
  intro t r
  cases n.frozen r
  exact ⟨_,(),.refl,LoopCofinal.arrow ((Regular.valid k).sorts trivial) k⟩

#print axioms result
end TowerTest
```

To replay this extra comparison, use a copy of main at fdbe9c2b. Place the snippet in TowerTest.lean beside the four supplement modules in a separate directory. In [replay-body.sh](../supplements/persistent-sorting/replay-body.sh), use that source directory, add FrontierResearch.DependentDomainLoop to the build and append TowerTest to the compilation loop. Replace the final two lines with `lake env leanchecker --fresh -v TowerTest`. Building just DependentDomainLoop omits dependencies of the supplement.

The full comparison passed with 278 dependency jobs and a fresh kernel replay of TowerTest. The result uses only propext and Quot.sound. No combined repository integration or central ledger change was made.
