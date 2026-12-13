import FrontierResearch.CompatibleSubstitutions.Replay
import FrontierResearch.PairedFit
import FrontierResearch.InertModel.LeafTest
import FrontierResearch.ContextTest

namespace FrontierResearch.CompatibleSubstitutions
open Tm Regular

/-- A single shared parameter can already fail at two empty words.
    Even convertible assignments in an arbitrary common extension fail. -/
theorem fork {S : Type _} {P : Spec S} {Γ : List (Tm S)} {a : S} {A B : Tm S}
    {m : Tm S} (l : Repair.Infer P Γ m (sort a))
    (r : Repair.Infer P Γ m (pi A B)) : False := by
  obtain ⟨_, t, g⟩ := r
  obtain ⟨_, _, rfl, _, _⟩ := t.pi_inv
  obtain ⟨_, _, z, _⟩ := SortPaths.commonDomain (Subject.sound g)
    (Subject.sound (Repair.exactSort l))
  cases z.fromSort

section Seven
open PairedFit.Test PairedFit.Test.Level

theorem seven :
    let T : Tm Level := pi (sort c) (sort c)
    let W := pi (sort d) T
    ∃ C, R spec [W, sort d] (app (var 0) (var 1)) C ∧ R spec [W, sort d] C (sort p) := by
  have u : R spec [] (sort d) (sort o) := .ax Ax.fresh
  have a : R spec [] (sort c) (sort p) := .ax Ax.cp
  have k : Plan spec older [sort d] (pi (sort c) (sort c)) (sort p) :=
    .wk (.prod (.ax Ax.cp) (.wk (.ax Ax.cp) a) Ru.pp) u
  exact pair inhabited.2.2.1 u .refl (.red .refl) .refl (.red .refl) k
theorem sevenFork :
    let T : Tm Level := pi (sort c) (sort c)
    R spec [] (sort c) (sort p) ∧ R spec [] T (sort p) ∧
    R spec [T, sort c] (var 1) (sort c) ∧ R spec [T, sort c] (var 0) T ∧
    ¬ ∃ (Δ : List (Tm Level)) (m : Tm Level), Repair.Infer spec Δ m (sort c) ∧ Repair.Infer spec Δ m T := by
  have a : R spec [] (sort c) (sort p) := .ax Ax.cp
  have b := Has.wk inhabited.1 a
  refine ⟨a, inhabited.1, .wk (.start a) b, .start b, ?_⟩
  rintro ⟨_, _, l, r⟩
  exact fork l r

end Seven

section Five
open InertModel.LeafTest InertModel.LeafTest.Level

theorem five :
    let W := pi (sort a) (sort a)
    ∃ C, R P [W, sort a] (app (var 0) (var 1)) C ∧ R P [W, sort a] C (sort o) := by
  have u : R P [] (sort a) (sort o) := .ax Ax.upper
  have w := Has.prod u (.wk u u) Ru.redex
  have k : Plan P older [sort a] (sort a) (sort o) := .wk (.ax Ax.upper) u
  exact pair w u .refl (.red .refl) .refl (.red .refl) k

theorem fiveLoss :
    Repair.Infer P [var 0, sort a] (var 0) (T.ren Nat.succ) ∧
    ¬ R P [var 0, sort a] (var 0) (T.ren Nat.succ) :=
  ⟨Repair.drop strict.2.1,strict.2.2⟩
end Five

section Changed
open ContextTest Universal Erasing

theorem changedLoss :
    R Ω (J :: Γ) m U ∧ R Ω (J :: Γ) T e ∧ Red T U ∧ ¬ R Ω (J :: Γ) m T :=
  ⟨changed.1,changed.2.1,changed.2.2,notExact⟩
end Changed

namespace One
open Delay

def A := app (lam star star) star
def W := pi A (var 0)
theorem step : Red A star := .beta (b := star)
theorem base : R P [] star star := .ax trivial
theorem sorted : R P [] A star :=
  .app (B := star) (.abs (.wk base base) (.prod (u := ()) base (.wk base base) trivial)) base

theorem strictPair :
    (¬ R P [star] (var 0) A) ∧
    ∃ C, R P [W, star] (app (var 0) (var 1)) C ∧ R P [W, star] C star := by
  have k : Plan P older [A] (var 0) star := .reduce (.start sorted) step
  have w : R P [] W star := .prod sorted (original k) trivial
  refine ⟨?_, pair w base .refl (.symm (.red step)) .refl (.symm (.red step)) k⟩
  intro h
  have r : Red star A := Pair.varInv h .zero
  cases r.fromSort

end One
end FrontierResearch.CompatibleSubstitutions
