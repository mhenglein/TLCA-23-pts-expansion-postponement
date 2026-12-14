import WorldCall

namespace FrontierResearch.ClosedWorld
open Tm Regular Root
open Spines (Spine feed convRen renId changeH expandH feedRed Stuck neutralStep)
open Alternating (Node Pool Incl usePool)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
open UpperCall (Moves)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M J : Pool S}
  {Γ Δ Ξ Z : List (Tm S)} {ρ τ : Nat → Nat} {j : Nat}
  {X Y A B T U f d k i m n b : Tm S} {xs : List (Tm S)}

/-- An ordinary renaming is enough for the typing under a new binder. -/
def Moves (P : Spec S) (Γ Δ : List (Tm S)) (ρ : Nat → Nat) :=
  ∀ ⦃m T⦄, D P Γ m T → D P Δ (m.ren ρ) (T.ren ρ)

def shift (ρ : Nat → Nat) (xs : List (Tm S)) := xs.map (fun a => a.ren ρ)

theorem shiftTwice (ρ τ : Nat → Nat) (xs : List (Tm S)) :
    shift τ (shift ρ xs) = shift (fun j => τ (ρ j)) xs := by
  simp only [shift, List.map_map, Function.comp_def, ren_ren]

theorem feedRen (m : Tm S) (xs : List (Tm S)) (ρ : Nat → Nat) :
    (feed m xs).ren ρ = feed (m.ren ρ) (shift ρ xs) := by
  induction xs generalizing m with
  | nil => rfl
  | cons a rest ih => exact ih (app m a)

/-- Retain the last literal assignment before the final conversion.
    The same assignment works for all ordinarily typed replacement heads. -/
structure Path (P : Spec S) (Γ : List (Tm S)) (A : Tm S) (xs : List (Tm S)) (W : Tm S) : Prop where
  sorted : ∃ s, D P Γ W (sort s)
  typed : ∀ ⦃Δ ρ g⦄, Moves P Γ Δ ρ → D P Δ g (A.ren ρ) →
    D P Δ (feed g (shift ρ xs)) (W.ren ρ)
  future : ∀ ⦃Δ ρ⦄, Map P Γ Δ ρ →
    Spine P (Upper P) Δ (A.ren ρ) (shift ρ xs) (W.ren ρ)

theorem literal (a : D P Γ A (sort s)) (p : Spine P (Upper P) Γ A xs U) :
    ∃ W, Conv W U ∧ Path P Γ A xs W := by
  induction p generalizing s with
  | nil c =>
    exact ⟨_, c, ⟨_, a⟩, fun _ _ _ _ d => d, fun _ _ _ => .nil (.red .refl)⟩
  | @cons T x X Y _ rest _ c b d q _ ih =>
    obtain ⟨_, y⟩ := codomain b
    obtain ⟨W, k, z⟩ := ih (instantiate y d)
    refine ⟨W, k, z.sorted, ?_, ?_⟩
    · intro Δ ρ g h m
      have f := Has.conv rfl m (h b) (convRen c ρ)
      have j : D P Δ (app g (x.ren ρ)) ((Y.inst x).ren ρ) := by
        rw [ren_inst]
        exact .app f (h d)
      exact z.typed h j
    · intro Δ ρ w
      have next := z.future w
      rw [ren_inst] at next
      exact .cons (convRen c ρ) (w.ordinary b) (w.ordinary d) (upperMove q w) next

theorem Path.move (p : Path P Γ A xs T) (w : Map P Γ Δ ρ) :
    Path P Δ (A.ren ρ) (shift ρ xs) (T.ren ρ) := by
  obtain ⟨_, d⟩ := p.sorted
  refine ⟨⟨_, w.ordinary d⟩, ?_, ?_⟩
  · intro Ξ τ g b c
    rw [ren_ren] at c
    rw [ren_ren, shiftTwice]
    exact p.typed (fun _ _ x => by simpa only [ren_ren] using b (w.ordinary x)) c
  · intro Ξ τ h
    rw [ren_ren, ren_ren, shiftTwice]
    exact p.future (w.thenMap h)


end FrontierResearch.ClosedWorld
