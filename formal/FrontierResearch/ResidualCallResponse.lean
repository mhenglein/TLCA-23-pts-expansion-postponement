import FrontierResearch.ResidualCallSupply

namespace FrontierResearch.ResidualCall
open Tm Regular
open NormalTelescope (applyConv)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q s t o : S} {A B T U : Tm S}
  {u v a b c d f g h m r w x y z : Tm S} {i j k l : Nat} {H : Source S}

def Reply (P : Spec S) (H : Source S) (Γ Δ : List (Tm S)) (m T : Tm S) :=
  ∃ U, Mark P H Γ T U ∧ Answer P Δ m U

/-- A condition on the result of each particular residual application.
    Only reduction-only applications can make a request. -/
def Returns (P : Spec S) (H : Source S) :=
  ∀ {Γ A b a T}, From P H Γ A b a → R P Γ (app (lam A b) a) T → Answer P Γ (b.inst a) T

theorem Reply.finish (x : Reply P H Γ Δ m T) : ∃ U, Red T U ∧ R P Δ m U := by
  obtain ⟨_, t, y⟩ := x
  obtain ⟨_, l, h⟩ := y.finish
  exact ⟨_, t.red.trans l, h⟩

theorem Reply.sort (x : Reply P H Γ Δ m (Tm.sort s)) : R P Δ m (Tm.sort s) := by
  obtain ⟨_, h, y⟩ := x.finish
  rwa [h.fromSort] at y

theorem Reply.project (x : Reply P H Γ Δ m T) (r : Red T U) (k : D P Γ f T) :
    Reply P H Γ Δ m U := by
  rcases regular k with ⟨_, rfl⟩ | ⟨_, d⟩
  · rwa [r.fromSort]
  obtain ⟨_, t, y⟩ := x
  obtain ⟨_, g, l⟩ := t.project r d
  exact ⟨_, g, y.cut l⟩

theorem Reply.apply (x : Reply P H Γ Δ f (pi A B)) (y : Reply P H Γ Δ b A)
    (t : Mark P H Γ a b) (d : D P Γ g (pi A B)) (k : D P Γ a A) :
    Reply P H Γ Δ (app f b) (B.inst a) := by
  rcases regular d with ⟨_, e⟩ | ⟨_, p⟩
  · cases e
  obtain ⟨_, l⟩ := codomain p
  obtain ⟨_, j, u⟩ := x
  obtain ⟨_, z, _, h, v⟩ := y
  cases j with
  | pi r s =>
    have c := h.conv.symm.trans ((Conv.red z.red).symm.trans (.red r.red))
    obtain ⟨_, q, w⟩ := u
    obtain ⟨_, _, o, i, f⟩ := q.feed (Subject.sound v) c
    exact ⟨_, s.inst t l k, _, f, applyConv (.reduce rfl w o) v i⟩

theorem Reply.beta (x : Reply P H Γ Δ (app (lam A b) a) T)
    (h : Returns P H) (o : From P H Δ A b a) : Reply P H Γ Δ (b.inst a) T := by
  obtain ⟨_, j, _, l, g⟩ := x
  obtain ⟨_, k, y⟩ := h o g
  exact ⟨_, j, _, l.trans k, y⟩

end FrontierResearch.ResidualCall
