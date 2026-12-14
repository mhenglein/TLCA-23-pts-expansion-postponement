import FrontierResearch.RigidPrefixProject

namespace FrontierResearch.RigidPrefix
open Tm Regular
open NormalTelescope (applyConv)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z : List (Tm S)} {q s t o : S} {A B X T U : Tm S}
  {u v a b c f g h m r w x y z : Tm S} {ρ : Nat → Nat} {i j k l : Nat}

/-- During the induction the old variables are renamed. At a binder its
    declared type can follow a marked step at the output depth. -/
structure Env (P : Spec S) (k : Nat) (Z Δ : List (Tm S)) (ρ : Nat → Nat) : Prop where
  valid : Valid P .only Δ
  get : ∀ {i T}, Lookup Z i T → ∃ U, Mark P k (T.ren ρ) U ∧ R P Δ (var (ρ i)) U

theorem Env.older (w : Env P k (A :: Z) Δ ρ) : Env P k Z Δ (fun i => ρ (i+1)) where
  valid := w.valid
  get h := by
    have g := w.get (.succ h)
    rwa [ren_ren] at g

theorem Env.up (w : Env P k Z Δ ρ) (u : Mark P k (A.ren ρ) X) (x : R P Δ X (sort s)) :
    Env P (k+1) (A :: Z) (X :: Δ) (under ρ) where
  valid := w.valid.extend x
  get l := by
    cases l with
    | zero =>
      rw [DependentDomain.raisedEq]
      exact ⟨_, u.wk, .start x⟩
    | succ g =>
      obtain ⟨_, r, y⟩ := w.get g
      rw [DependentDomain.raisedEq]
      exact ⟨_, r.wk, .wk y x⟩

theorem initial (v : Valid P .only Γ) : Env P k Γ Γ id := by
  refine ⟨v, ?_⟩
  intro i T h
  rw [Spines.renId]
  exact ⟨_, .id _, v.vars h⟩

def Reply (P : Spec S) (k : Nat) (Γ : List (Tm S)) (m T : Tm S) :=
  ∃ U, Mark P k T U ∧ Answer P k Γ m U

theorem Reply.finish (x : Reply P k Γ m T) : ∃ U, Red T U ∧ R P Γ m U := by
  obtain ⟨_, t, y⟩ := x
  obtain ⟨_, l, h⟩ := y.finish
  exact ⟨_, t.red.trans l, h⟩

theorem Reply.sort (x : Reply P k Γ m (Tm.sort s)) : R P Γ m (Tm.sort s) := by
  obtain ⟨_, h, y⟩ := x.finish
  rwa [h.fromSort] at y

theorem Reply.project (x : Reply P k Γ m T) (r : Red T U) : Reply P k Γ m U := by
  obtain ⟨_, t, y⟩ := x
  obtain ⟨_, g, l⟩ := t.project r
  exact ⟨_, g, y.cut l⟩

theorem Reply.apply (x : Reply P k Γ f (pi A B)) (y : Reply P k Γ b A)
    (t : Mark P k a b) : Reply P k Γ (app f b) (B.inst a) := by
  obtain ⟨_, j, u⟩ := x
  obtain ⟨_, z, _, h, v⟩ := y
  cases j with
  | pi r s =>
    have c := h.conv.symm.trans ((Conv.red z.red).symm.trans (.red r.red))
    obtain ⟨_, q, w⟩ := u
    obtain ⟨_, _, o, i, g⟩ := q.feed b
    exact ⟨_, s.inst t, _, g, applyConv (.reduce rfl w o) v (c.trans i)⟩

end FrontierResearch.RigidPrefix
