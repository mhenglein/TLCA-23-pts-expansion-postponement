import FrontierResearch.CompatibleSubstitutions.Replay
import FrontierResearch.Thin

namespace FrontierResearch.CompatibleSubstitutions
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {U W C : Tm S} {p q s : S}

private def twice (m : Tm S) := (m.ren Nat.succ).ren Nat.succ
private def body (B : Tm S) := (B.ren (under Nat.succ)).ren (under Nat.succ)

private theorem cancel (B : Tm S) : (body B).inst (var 1) = B.ren Nat.succ := by
  unfold body inst
  rw [sub_ren, sub_ren, ren_as_sub B Nat.succ]
  apply congrArg (fun σ => B.sub σ)
  funext i
  cases i <;> rfl

private theorem pull {A B : Tm S} (r : Red (twice W) (pi A B)) :
    ∃ X Y, Red W (pi X Y) ∧ A = twice X ∧ B = body Y := by
  let d := fun i : Nat => i.pred.pred
  let j := fun i : Nat => i+2
  have g := (r.ren Nat.pred).ren Nat.pred
  unfold twice at g
  rw [Thin.lower, Thin.lower, ren_ren] at g
  have h : (pi A B).ren id = (pi A B).ren (fun i => j (d i)) := by
    apply Thin.through r
    unfold twice
    simp only [ren_ren]
    rfl
  rw [Spines.renId, ← ren_ren, show j = fun i => Nat.succ (Nat.succ i) from rfl,
    ← ren_ren] at h
  exact ⟨_, _, g, (Tm.pi.inj h).1, (Tm.pi.inj h).2⟩

/-- Keep the actual answer and its sort. No normalization or uniqueness. -/
theorem extract (u : R P Γ U (sort q))
    (k : R P (W.ren Nat.succ :: U :: Γ) (app (var 0) (var 1)) C)
    (l : R P (W.ren Nat.succ :: U :: Γ) C (sort s)) :
    ∃ A B, Red W (pi A B) ∧ Red U A ∧ R P (U :: Γ) B (sort s) ∧
      C = B.ren Nat.succ := by
  obtain ⟨_, _, f, x, r⟩ := Pair.appInv k
  obtain ⟨A, B, g, rfl, rfl⟩ := pull (W := W) (Pair.varInv f .zero)
  rw [cancel] at r
  have t := ((Pair.varInv x (.succ .zero)).ren Nat.pred).ren Nat.pred
  change Red (((twice U).ren Nat.pred).ren Nat.pred)
    (((twice A).ren Nat.pred).ren Nat.pred) at t
  unfold twice at t
  simp only [Thin.lower] at t
  have b := r.ren Nat.pred
  rw [Thin.lower] at b
  refine ⟨A, _, g.trans (.pi .refl b), t, Thin.drop (valid (.start u)) l r, ?_⟩
  rw [ren_ren, ← Spines.renId C] -- use support preservation
  simp only [ren_ren]
  apply Thin.through r
  rw [ren_ren, ren_ren]
  rfl

theorem exactPair (w : R P Γ W (sort p)) (u : R P Γ U (sort q)) :
    (∃ C, R P (W.ren Nat.succ :: U :: Γ) (app (var 0) (var 1)) C ∧
      R P (W.ren Nat.succ :: U :: Γ) C (sort s)) ↔
    ∃ A B, Red W (pi A B) ∧ Red U A ∧ R P (U :: Γ) B (sort s) := by
  constructor
  · rintro ⟨_, k, l⟩
    obtain ⟨_, _, g, t, h, _⟩ := extract u k l
    exact ⟨_, _, g, t, h⟩
  · rintro ⟨A, B, g, t, h⟩
    have f : R P (W.ren Nat.succ :: U :: Γ) (var 0) (twice W) := .start (.wk w u)
    have x : R P (W.ren Nat.succ :: U :: Γ) (var 1) (twice U) := .wk (.start u) (.wk w u)
    have k := Has.app (B := body B) (.reduce rfl f ((g.ren Nat.succ).ren Nat.succ))
      (.reduce rfl x ((t.ren Nat.succ).ren Nat.succ))
    rw [cancel] at k
    exact ⟨_, k, .wk h (.wk w u)⟩

end FrontierResearch.CompatibleSubstitutions
