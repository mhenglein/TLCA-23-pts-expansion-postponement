import FrontierResearch.RigidPrefixLaws

namespace FrontierResearch.RigidPrefix
open Tm Regular
open NormalTelescope (applyConv prod)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e s t : S} {A B T U : Tm S}
  {u v a b c d f g h m r x y z : Tm S} {σ : Nat → Tm S} {i j k l : Nat}

def Answer (P : Spec S) (k : Nat) (Γ : List (Tm S)) (m T : Tm S) :=
  ∃ U, Fits P k T U ∧ R P Γ m U

theorem Answer.finish (x : Answer P k Γ m T) : ∃ U, Red T U ∧ R P Γ m U := by
  obtain ⟨_, h, y⟩ := x
  obtain ⟨_, g, j⟩ := h.conv.join
  exact ⟨_, g, .reduce rfl y j⟩

theorem Answer.sort (x : Answer P k Γ m (Tm.sort s)) : R P Γ m (Tm.sort s) := by
  obtain ⟨_, r, y⟩ := x.finish
  rwa [r.fromSort] at y

theorem Answer.app (f₀ : Answer P k Γ f (pi A B)) (a₀ : Answer P k Γ a A) :
    Answer P k Γ (app f a) (B.inst a) := by
  obtain ⟨_, u, x⟩ := f₀
  obtain ⟨_, j, y⟩ := a₀
  obtain ⟨_, _, r, c, h⟩ := u.feed a
  exact ⟨_, h, applyConv (.reduce rfl x r) y (j.conv.symm.trans c)⟩

structure SupplyMap (P : Spec S) (k : Nat) (Z Γ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  valid : Valid P .only Γ
  get : ∀ {j A}, Lookup Z j A → Answer P k Γ (σ j) (A.sub σ)

theorem SupplyMap.tail (h : SupplyMap P k (A :: Z) Γ σ) :
    SupplyMap P k Z Γ (NormalTelescope.tail σ) where
  valid := h.valid
  get l := by
    have v := h.get (.succ l)
    rwa [sub_ren] at v

theorem SupplyMap.up (h : SupplyMap P k Z Γ σ) (x : R P Γ (A.sub σ) (sort s)) :
    SupplyMap P (k+1) (A :: Z) (A.sub σ :: Γ) (lift σ) where
  valid := h.valid.extend x
  get l := by
    cases l with
    | zero => rw [sub_ren_succ]; exact ⟨_, .same, .start x⟩
    | succ l =>
      obtain ⟨_, t, y⟩ := h.get l
      rw [sub_ren_succ]
      exact ⟨_, t.wk, .wk y x⟩

theorem supply (d : R P Z m T) (h : SupplyMap P k Z Γ σ) :
    Answer P k Γ (m.sub σ) (T.sub σ) := by
  induction d generalizing Γ σ k with
  | ax t => exact ⟨_, .same, h.valid.sorts t⟩
  | start => exact h.get .zero
  | wk _ _ t _ =>
    rw [sub_ren, sub_ren]
    exact t h.tail
  | prod _ _ rule t u =>
    have y := (t h).sort
    exact ⟨_, .same, .prod y (u (h.up y)).sort rule⟩
  | abs _ _ t u =>
    have y := (u h).sort
    obtain ⟨_, _, a, b, rule⟩ := Pair.form y
    obtain ⟨_, k, x⟩ := t (h.up a)
    obtain ⟨_, r, z, g⟩ := k.test b
    exact ⟨_, g.cod, .abs (.reduce rfl x r) (.prod a z rule)⟩
  | app _ _ t u =>
    obtain ⟨_, k, y⟩ := t h
    obtain ⟨_, l, x⟩ := u h
    rw [sub_inst]
    exact Answer.app ⟨_, k, y⟩ ⟨_, l, x⟩
  | conv e => cases e
  | reduce _ _ r t =>
    obtain ⟨_, k, y⟩ := t h
    exact ⟨_, k.cut (r.sub σ), y⟩

theorem replace (x : R P (A :: Γ) b B) (y : Answer P k Γ a A) :
    Answer P k Γ (b.inst a) (B.inst a) := by
  obtain ⟨_, g, z⟩ := y
  apply supply x (σ := single a)
  refine ⟨valid z, ?_⟩
  intro i T h
  rw [← inst]
  cases h with
  | zero => rw [inst_ren_succ]; exact ⟨_, g, z⟩
  | succ k => rw [inst_ren_succ]; exact ⟨_, .same, (valid z).vars k⟩

theorem Answer.cut (x : Answer P k Γ m T) (r : Red T U) : Answer P k Γ m U := by
  obtain ⟨_, h, y⟩ := x
  exact ⟨_, h.cut r, y⟩

end FrontierResearch.RigidPrefix
