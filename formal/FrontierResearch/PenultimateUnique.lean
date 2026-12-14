import FrontierResearch.PenultimateFrontier

namespace FrontierResearch.Penultimate
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules seven sevenNF)
open HeadCall (CanType Recover)
open ExtraArgument.Fixed (NF)
open SortArgument (five)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p t : S} {T W : Tm S}
  {u v a g h n r y : Tm S} {σ : Nat → Tm S} {k : Nat}

/-- The entire R spectrum of the variable call is one normal term.
    That term has ordinary sort e, yet no R assignment. -/
structure Unique (P : Spec S) (Γ : List (Tm S)) (W : Tm S) (e : S) : Prop where
  domain : R P Γ W (sort e)
  head : TwinStream.Head W (meet e)
  ordinary : D P Γ (seven e) (sort e)
  types : ∀ {T}, R P (W :: Γ) (SortArgument.call e) T ↔ T = sh (seven e)
  none : ¬ Recover P (W :: Γ) (sh (seven e))
  noProduct : ¬ Recover P Γ (meet e)
  noFive : ¬ Recover P (W :: Γ) (five e)

theorem unique (r : Rules P e) (p : Pairing P Γ Z σ e)
    (k : ¬ CanType P Γ (seven e)) :
    Unique P Γ (right Z σ e) e := by
  have g : ¬ Recover P Γ (seven e) := by
    rintro ⟨_, t, a⟩
    cases (sevenNF e).frozen t
    exact k a
  refine ⟨p.actual, p.snd, Subject.reduction (Subject.sound p.first) p.fst.red, ?_,
    fun t => g (ContextForce.drop (valid p.actual) t), ?_, ?_⟩
  · intro T
    constructor
    · intro y
      have t := SortArgument.principal p.snd y
      rw [inst_ren_succ] at t
      exact ((sevenNF e).ren _).frozen t
    · rintro rfl
      have a := SortArgument.applyAtSort r.toRules p.actual p.snd.red
      rw [inst_ren_succ] at a
      exact a
  · rintro ⟨_, t, _, a⟩
    cases p.normal.frozen t
    obtain ⟨_, y⟩ := codomain a
    exact g (ContextForce.drop (valid p.actual) ⟨_, .refl, _, y⟩)
  · rintro ⟨_, t, y⟩
    have n : NF (five e) := .lam .sort (.app .var .sort (by intro _ _ g; cases g))
    cases n.frozen t
    exact failedFive r p k y

theorem Unique.notEP (h : Unique P Γ W e) : ¬ EP P := by
  intro u
  have v := Repair.exactSort (Repair.drop (u _ _ _ h.ordinary))
  exact h.none ⟨_, .refl, _, .wk v h.domain⟩

end FrontierResearch.Penultimate
