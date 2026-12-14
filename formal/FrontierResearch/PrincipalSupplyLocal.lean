import FrontierResearch.PrincipalSupplyTag

namespace FrontierResearch.PrincipalSupply
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open NormalTelescope (Rules Tel prod feed Params Later Model Locals move raised lifted
  represent ClosedSpecializes closedRen)
open ActualIdentity (copy)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p s t : S}
  {A B X Y T U M f g b c a m n z : Tm S} {ρ : Nat → Nat} {i j k l : Nat} {w v : Params P}

theorem localsOf (z : Tel P Γ) (w : Params P) : Locals w Γ Γ := by
  induction z with
  | nil => exact .nil
  | cons z n x j =>
    exact .cons j n (SingleChange.longer (SingleChange.concat z.valid w.tel.valid) x)
      (by rw [ActualIdentity.bound x]; exact .refl)

theorem raisedSub (Γ : List (Tm S)) (ρ : Nat → Nat) :
    (fun i => var (S := S) (raised Γ ρ i)) = lifted Γ (fun i => var (ρ i)) := by
  induction Γ with
  | nil => rfl
  | cons _ _ j =>
    rw [raised, lifted, ← j]
    funext i; cases i <;> rfl

theorem fixed (x : R P Γ m T) (ρ : Nat → Nat) : m.ren (raised Γ ρ) = m := by
  rw [ren_as_sub, raisedSub, ActualIdentity.bound x]

theorem fixedMove (z : Tel P Γ) (ρ : Nat → Nat) : move Γ ρ = Γ := by
  induction z with
  | nil => rfl
  | cons _ _ x j => rw [move, fixed x, j]

theorem modelUp (z : Tel P Γ) (x : Model w Γ T p X) (h : Later w v ρ) :
    Model v Γ T p (X.ren (raised Γ ρ)) := by
  have k := x.shift (localsOf z w) h
  rwa [fixedMove z] at k

theorem choose (r : Rules P e) (test : ClosedSpecializes P e) (z : Tel P Γ)
    (x : D P Γ A (sort s)) (y : D P (A :: Γ) B (sort t)) :
    ∃ w : Params P, ∃ X Y, Model w Γ A s X ∧ Model w (X :: Γ) B t Y := by
  obtain ⟨_, _, _, _, _, a, b⟩ :=
    NormalTelescope.representsPair (represent r test x) (represent r test y)
      (localsOf z (NormalTelescope.emptyParams P))
  rw [fixedMove z] at a b
  exact ⟨_, _, _, a, b⟩

/-- Reopening the unchanged locals gives the literal copy, before
    performing any of its contractions. -/
theorem openAt (z : Tel P Γ)
    (x : R P v.ctx f ((prod Γ T).ren ρ)) (n : NF f) (l : NonLam f)
    (y : R P [] M U) (c : f.sub v.sub = M) :
    ∃ g, R P (Γ ++ v.ctx) g (T.ren (raised Γ ρ)) ∧ NF g ∧ NonLam g ∧
      g.sub (lifted Γ v.sub) = feed Γ var M := by
  induction z generalizing T with
  | nil => exact ⟨_, x, n, l, c⟩
  | @cons Γ A p z _ a j =>
    obtain ⟨g, u, i, k, b⟩ := j (T := pi A T) x
    rw [ren, fixed a] at u
    have w := ContextInput.fresh (SingleChange.longer
      (SingleChange.concat z.valid v.tel.valid) a) u
    refine ⟨_, w, .app (i.ren _) .var (NonLam.ren k _), (by intro _ _ eq; cases eq), ?_⟩
    rw [lifted, sub, sub_ren_succ, b, NormalTelescope.feedRen, closedRen y]
    rfl

end FrontierResearch.PrincipalSupply
