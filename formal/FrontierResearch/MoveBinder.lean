import FrontierResearch.Thin

namespace FrontierResearch.MoveBinder
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {A B X T : Tm S} {p q : S}

private def twice (m : Tm S) := (m.ren Nat.succ).ren Nat.succ
private def body (B : Tm S) := (B.ren (under Nat.succ)).ren (under Nat.succ)

/-- x is index one under the new declaration f. -/
private theorem undo (B : Tm S) : (body B).inst (var 1) = B.ren Nat.succ := by
  unfold body inst
  rw [sub_ren, sub_ren, ren_as_sub B Nat.succ]
  apply congrArg (fun σ => B.sub σ)
  funext i
  cases i <;> rfl

private theorem path (h : R P ((pi A B).ren Nat.succ :: X :: Γ) (app (var 0) (var 1)) T) :
    Red (B.ren Nat.succ) T := by
  obtain ⟨_, _, g, _, t⟩ := Pair.appInv h
  obtain ⟨_, _, eq, _, r⟩ := Red.pi_inv (A := twice A) (B := body B) (Pair.varInv g .zero)
  cases eq
  rw [← undo]
  exact (r.sub (single (var 1))).trans t

/-- Only a convertible sorting is needed for the new declaration. There is
    no use of a term inhabiting the old product or either domain. -/
theorem change (test : Pair.Test P) (w : R P Γ (pi A B) (sort p))
    (x : R P Γ X (sort q)) (c : Conv A X) :
    ∃ C s, Red B C ∧ R P (X :: Γ) C (sort s) := by
  obtain ⟨_, a, b⟩ := c.join
  have z := Has.wk w x
  have f : R P ((pi A B).ren Nat.succ :: X :: Γ)
      (var 0) (pi (twice A) (body B)) := .start z
  have g : R P ((pi A B).ren Nat.succ :: X :: Γ)
      (var 1) (twice X) := .wk (.start x) z
  have h := Has.app (.reduce rfl f (.pi ((a.ren Nat.succ).ren Nat.succ) .refl))
    (.reduce rfl g ((b.ren Nat.succ).ren Nat.succ))
  obtain ⟨C, s, d, k⟩ := test w x h
  have r := path d
  have u := r.ren Nat.pred
  rw [Thin.lower] at u
  exact ⟨_, s, u, Thin.drop ((valid x).extend x) k r⟩

end FrontierResearch.MoveBinder
