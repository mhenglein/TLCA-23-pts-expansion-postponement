import FrontierResearch.DomainDescentHead

namespace FrontierResearch.DomainDescent
open Tm Regular
open NormalTelescope (prod)
open Uniqueness (view)
open ResidualCall (Source From Failure Block Answer)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {p s t : S} {A B T U V : Tm S}
  {u v a b c d f g h m n r w x y z : Tm S} {i j k l : Nat} {H : Source S}

/-- No compatible assignment at the literal contractum.
    A later reduct is a different question. -/
def Direct (P : Spec S) (H : Source S) :=
  ∃ Γ A b a T, From P H Γ A b a ∧ R P Γ (app (lam A b) a) T ∧
    ¬ Repair.Infer P Γ (b.inst a) T

theorem direct (h : Head P H Γ m n) (x : R P Γ m T)
    (k : ¬ Repair.Infer P Γ n T) : Direct P H := by
  induction h generalizing T with
  | root g => exact ⟨_, _, _, _, _, g, x, k⟩
  | left _ i =>
    obtain ⟨_, _, f, a, t⟩ := Pair.appInv x
    apply i f
    rintro ⟨_, r, y⟩
    obtain ⟨_, _, rfl, l, u⟩ := r.pi_inv
    obtain ⟨_, g, z⟩ := (Conv.trans (.symm (.red t)) (.red (u.sub (Tm.single _)))).join
    exact k ⟨_, g, .reduce rfl (.app y (.reduce rfl a l)) z⟩
  | right _ i =>
    cases view (Subject.sound x) with
    | prod _ _ _ c =>
      obtain ⟨_, t, r⟩ := c.join
      rw [t.fromSort] at r
      obtain ⟨_, _, a, b, u⟩ := Pair.form (Has.reduce rfl x r)
      exact i b fun g => k ⟨_, r, .prod a (Repair.exactSort g) u⟩

theorem noConv (h : ¬ Repair.Infer P Γ m T) (x : R P Γ m U) : ¬ Conv T U := by
  intro c
  obtain ⟨_, l, r⟩ := c.join
  exact h ⟨_, l, .reduce rfl x r⟩

theorem Direct.failure (d : Direct P H) : Failure P H := by
  obtain ⟨_, _, _, _, _, g, x, k⟩ := d
  exact ResidualCall.fail fun w => k (w g x).finish

def Inverted (P : Spec S) (H : Source S) :=
  ∃ Γ A b a T B V s, From P H Γ A b a ∧ R P Γ (app (lam A b) a) T ∧
    R P Γ (pi A B) (sort s) ∧ R P (A :: Γ) b B ∧ R P Γ a V ∧ Red A V ∧
    Red (B.inst a) T ∧ D P Γ (b.inst a) T ∧
    (∀ U, R P Γ (b.inst a) U → ¬ Conv (B.inst a) U) ∧ ¬ Answer P Γ a A ∧ Block P Γ A V

theorem Direct.invert (d : Direct P H) : Inverted P H := by
  obtain ⟨Γ, A, b, a, T, g, x, n⟩ := d
  obtain ⟨_, _, f, y, t⟩ := Pair.appInv x
  obtain ⟨_, _, r, u, p⟩ := Repair.generation f
  obtain ⟨_, _, eq, l, j⟩ := r.pi_inv
  cases eq
  have v := (j.sub (Tm.single a)).trans t
  have k : ¬ Answer P Γ a A := fun w => n ((ResidualCall.replace u w).cut v).finish
  exact ⟨_, _, _, _, _, _, _, _, g, x, p, u, y, l, v, Subject.reduction (Subject.sound x) .beta,
    fun _ z c => noConv n z ((Conv.red v).symm.trans c), k, ResidualCall.cannotAgree k y (.red l)⟩

end FrontierResearch.DomainDescent
