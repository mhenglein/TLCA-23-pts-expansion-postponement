import FrontierResearch.HeadFrame
import FrontierResearch.ProductHead
import FrontierResearch.Thin

namespace FrontierResearch.PairWitness
open Tm Regular TwinStream
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {W U A B T : Tm S} {p q : S}

abbrev up (m : Tm S) := m.ren Nat.succ
abbrev ctx (Γ : List (Tm S)) (W U : Tm S) := up W :: U :: Γ
abbrev call : Tm S := app (var 0) (var 1)

def Answer (P : Spec S) (Γ : List (Tm S)) (W U : Tm S) : Prop :=
  ∃ T s, R P (ctx Γ W U) call T ∧ R P (ctx Γ W U) T (sort s)

private def body (B : Tm S) := (B.ren (under Nat.succ)).ren (under Nat.succ)

private theorem cancel (B : Tm S) : (body B).inst (var 1) = up B := by
  unfold body inst up
  rw [sub_ren, sub_ren, ren_as_sub B Nat.succ]
  apply congrArg (fun σ => B.sub σ)
  funext i
  cases i <;> rfl

/-- Strip the two fresh positions from a raw reduction, without any inhabitants. -/
private theorem lower (r : Red (up (up W)) T) :
    Red W ((T.ren Nat.pred).ren Nat.pred) := by
  have h := (r.ren Nat.pred).ren Nat.pred
  unfold up at h
  rwa [Thin.lower, Thin.lower] at h

theorem exposure (d : R P (ctx Γ W U) call T) :
    ∃ A B, Head W (pi A B) ∧ Conv A U := by
  obtain ⟨_, _, f, x, _⟩ := Pair.appInv d
  have l := lower (W := W) (Pair.varInv f .zero)
  have k := lower (W := U) (Pair.varInv x (.succ .zero))
  obtain ⟨A, B, h⟩ := HeadFrame.readyOf (WeakHead.standard l)
  obtain ⟨_, _, eq, a, _⟩ := (h.factor l).pi_inv
  cases eq
  exact ⟨A, B, h, (Conv.red a).trans (.symm (.red k))⟩

/-- Factor *each* assignment with its exact endpoint through the first product.
    The exposed product itself need have no R sorting. -/
theorem below (h : Head W (pi A B)) (d : R P (ctx Γ W U) call T) : Red (up B) T := by
  obtain ⟨_, _, f, _, r⟩ := Pair.appInv d
  have z : Head (up (up W)) (pi (up (up A)) (body B)) :=
    (h.ren Nat.succ).ren Nat.succ
  obtain ⟨_, _, eq, _, b⟩ := (z.factor (Pair.varInv f .zero)).pi_inv
  cases eq
  rw [← cancel]
  exact (b.sub (single (var 1))).trans r

theorem initial (w : R P Γ W (sort p)) (u : R P Γ U (sort q))
    (h : Head W (pi A B)) (c : Conv A U) : R P (ctx Γ W U) call (up B) := by
  obtain ⟨_, a, b⟩ := c.join
  have f : R P (ctx Γ W U) (var 0) (up (up W)) := .start (.wk w u)
  have x : R P (ctx Γ W U) (var 1) (up (up U)) := .wk (.start u) (.wk w u)
  have l := h.red.trans (.pi a .refl)
  rw [← cancel]
  exact .app (.reduce rfl f ((l.ren Nat.succ).ren Nat.succ))
    (.reduce rfl x ((b.ren Nat.succ).ren Nat.succ))

theorem principal (w : R P Γ W (sort p)) (u : R P Γ U (sort q))
    (h : Head W (pi A B)) (c : Conv A U) :
    R P (ctx Γ W U) call T ↔ Red (up B) T :=
  ⟨below h, fun r => .reduce rfl (initial w u h c) r⟩

/-- One fixed raw term suffices in the shorter context. No relation
    between the sort obtained and either input sort is required. -/
theorem answer (w : R P Γ W (sort p)) (u : R P Γ U (sort q))
    (h : Head W (pi A B)) (c : Conv A U) :
    Answer P Γ W U ↔ ∃ C s, Red B C ∧ R P (U :: Γ) C (sort s) := by
  constructor
  · rintro ⟨_, _, d, t⟩
    have r := below h d
    have l := r.ren Nat.pred
    unfold up at l
    rw [Thin.lower] at l
    exact ⟨_, _, l, Thin.drop ((valid u).extend u) t r⟩
  · rintro ⟨_, _, r, t⟩
    exact ⟨_, _, (principal w u h c).mpr (r.ren Nat.succ), .wk t (.wk w u)⟩

end FrontierResearch.PairWitness
