import FrontierResearch.PrincipalSupplyRecover

namespace FrontierResearch.PrincipalSupply
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalTelescope (Rules Tel prod ClosedSpecializes)
open Uniqueness (view)
universe u
variable {S : Type u} {P : Spec S} {Γ Ξ : List (Tm S)} {e p s : S}
  {A B T U g b c a d m n z : Tm S} {i j k l : Nat}

def Answer (P : Spec S) (Γ : List (Tm S)) (m T : Tm S) :=
  Found P Γ m T ∨ ∃ p, R P Γ m (sort p) ∧ Conv (sort p) T

theorem Answer.matched (h : Answer P Γ m T) : ∃ U, R P Γ m U ∧ Conv U T := by
  rcases h with ⟨_, _, k, _, c⟩ | ⟨_, k, c⟩ <;> exact ⟨_, k, c⟩

theorem Answer.sort (h : Answer P Γ m (Tm.sort s)) : R P Γ m (Tm.sort s) := by
  obtain ⟨_, x, c⟩ := h.matched
  exact .reduce rfl x (NF.sort.down c)

theorem Answer.sorted (h : Answer P Γ m T) (d : D P Γ T (Tm.sort s)) : Found P Γ m T := by
  rcases h with k | ⟨_, x, c⟩
  · exact k
  obtain ⟨_, a⟩ := NormalTelescope.hasAxiom (Subject.reduction d (NF.sort.down c.symm))
  exact ⟨_, _, x, (valid x).sorts a, c⟩

theorem normal (r : Rules P e) (test : ClosedSpecializes P e)
    (z : Tel P Γ) (n : NF m) (d : D P Γ m T) : Answer P Γ m T := by
  induction n generalizing Γ T with
  | var =>
    cases view d with
    | varAt l c =>
      obtain ⟨_, y⟩ := FailedReturn.assigned z.valid l
      exact .inl ⟨_, _, z.valid.vars l, y, c⟩
  | sort =>
    cases view d with
    | ax a c => exact .inr ⟨_, z.valid.sorts a, c⟩
  | pi v _ i j =>
    cases view d with
    | prod x y g c =>
      have k := (i z x).sort
      exact .inr ⟨_, .prod k (j (.cons z v k) y).sort g, c⟩
  | lam v n i j =>
    cases view d with
    | abs h w c =>
      cases view w with
      | prod x y g _ =>
        have k := (i z x).sort
        have l := (j (.cons z v k) h).sorted y
        exact .inl ((abstraction r test z k y g v n l).change c)
  | app nf na l i j =>
    cases view d with
    | app x y c =>
      rcases regular x with ⟨_, eq⟩ | ⟨_, h⟩
      · cases eq
      cases view h with
      | prod a b g _ =>
        exact .inl ((application r test z a b g nf na l
          ((i z x).sorted h) ((j z y).sorted a)).change c)

theorem previous (h : D P (A :: Γ) B T) : ∃ p, D P Γ A (sort p) := by
  generalize e : A :: Γ = Ξ at h
  induction h with
  | ax => cases e
  | start d | wk _ d => cases e; exact ⟨_, d⟩
  | prod _ _ _ i _ | app _ _ i _ | conv _ _ _ _ i _ => exact i e
  | abs _ _ _ i => exact i e
  | reduce bad => cases bad

theorem normalContext (r : Rules P e) (test : ClosedSpecializes P e)
    (v : Valid P .ordinary Γ) (n : ∀ {i A}, Lookup Γ i A → NF A) : Tel P Γ := by
  induction Γ with
  | nil => exact .nil
  | cons A Γ j =>
    obtain ⟨_, a⟩ := previous (v.vars .zero)
    have l (m : Tm S) (h : NF (sh m)) : NF m := by
      have y := h.ren Nat.pred
      rw [sh, Thin.lower] at y
      exact y
    have z := j (valid a) (fun h => l _ (n (.succ h)))
    have k := l A (n .zero)
    exact .cons z k (normal r test z k a).sort

end FrontierResearch.PrincipalSupply
