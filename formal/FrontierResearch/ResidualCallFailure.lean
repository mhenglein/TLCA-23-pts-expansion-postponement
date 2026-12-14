import FrontierResearch.ResidualCallCarry

namespace FrontierResearch.ResidualCall
open Tm Regular
open FreshApplied (Fresh)
open DependentRead (Allows)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e s t : S} {A B T V : Tm S}
  {u v a b c d g h n r w x y z : Tm S} {j k l : Nat} {H : Source S}

/-- Even after inverting the redex, neither its actual nor the
    contractum admits a related assignment. -/
def Failure (P : Spec S) (H : Source S) :=
  ∃ Γ A b a B V T s, From P H Γ A b a ∧
    R P Γ (pi A B) (sort s) ∧ R P (A :: Γ) b B ∧ R P Γ a V ∧ Red A V ∧
    Red (B.inst a) T ∧ R P Γ (app (lam A b) a) T ∧
    ¬ Answer P Γ (b.inst a) T ∧ ¬ Answer P Γ (b.inst a) (B.inst a) ∧
    ¬ Answer P Γ a A ∧ Block P Γ A V

theorem fail (j : ¬ Returns P H) : Failure P H := by
  have h : ∃ Γ A b a T, From P H Γ A b a ∧ R P Γ (app (lam A b) a) T ∧
      ¬ Answer P Γ (b.inst a) T := by
    apply Classical.byContradiction
    intro u
    exact j fun g t => Classical.byContradiction fun n => u ⟨_, _, _, _, _, g, t, n⟩
  obtain ⟨Γ, A, b, a, T, g, x, n⟩ := h
  obtain ⟨_, _, l, y, k⟩ := Pair.appInv x
  obtain ⟨_, _, r, v, u⟩ := Repair.generation l
  obtain ⟨_, _, eq, t, c⟩ := r.pi_inv
  cases eq
  have d := (c.sub (single a)).trans k
  have bad : ¬ Answer P Γ a A := fun z => n ((replace v z).cut d)
  refine ⟨_, _, _, _, _, _, _, _, g, u, v, y, t, d, x, n, fun z => n (z.cut d), bad, ?_⟩
  exact Classical.byContradiction fun z => bad ⟨_, ⟨.red t, z⟩, y⟩

theorem failure : (¬ Returns P H) ↔ Failure P H := by
  refine ⟨fail, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, g, _, _, _, _, _, x, n, _⟩ k
  exact n (k g x)

theorem Failure.forbidden (h : Failure P H) (w : Fresh P e) : ¬ Allows P e H.ann := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _, t, _⟩, _, _, y, l, _, _, _, _, n, _⟩ := h
  exact fun a => n (.ofOutput w (a t y (.symm (.red l))))

theorem cannotAgree (n : ¬ Answer P Γ a A) (y : R P Γ a V) (c : Conv A V) :
    Block P Γ A V :=
  Classical.byContradiction fun z => n ⟨_, ⟨c, z⟩, y⟩

end FrontierResearch.ResidualCall
