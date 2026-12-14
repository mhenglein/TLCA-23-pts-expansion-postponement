import FrontierResearch.ResidualCallCod

namespace FrontierResearch.ResidualCall
open Tm Regular
open NormalTelescope (prod)
open FreshApplied (Fresh)
open DependentRead (Output)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e s t : S} {A B T U : Tm S}
  {u v a b d g h m r w x y z : Tm S} {σ : Nat → Tm S} {i j k l : Nat}

structure SupplyMap (P : Spec S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  valid : Valid P .only Γ
  get : ∀ {j A}, Lookup Z j A → Answer P Γ (σ j) (A.sub σ)

theorem SupplyMap.tail (h : SupplyMap P (A :: Z) Γ σ) :
    SupplyMap P Z Γ (NormalTelescope.tail σ) where
  valid := h.valid
  get l := by
    have v := h.get (.succ l)
    rwa [sub_ren] at v

theorem SupplyMap.up (h : SupplyMap P Z Γ σ) (x : R P Γ (A.sub σ) (sort s)) :
    SupplyMap P (A :: Z) (A.sub σ :: Γ) (lift σ) where
  valid := h.valid.extend x
  get l := by
    cases l with
    | zero => rw [sub_ren_succ]; exact ⟨_, .same, .start x⟩
    | succ l =>
      obtain ⟨_, t, y⟩ := h.get l
      rw [sub_ren_succ]
      exact ⟨_, t.wk x, .wk y x⟩

theorem supply (d : R P Z m T) (h : SupplyMap P Z Γ σ) :
    Answer P Γ (m.sub σ) (T.sub σ) := by
  induction d generalizing Γ σ with
  | ax k => exact ⟨_, .same, h.valid.sorts k⟩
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
    exact ⟨_, g.cod (Subject.sound a), .abs (.reduce rfl x r) (.prod a z rule)⟩
  | app _ _ t u =>
    obtain ⟨_, k, y⟩ := t h
    obtain ⟨_, l, x⟩ := u h
    rw [sub_inst]
    exact Answer.app ⟨_, k, y⟩ ⟨_, l, x⟩
  | conv e => cases e
  | reduce _ _ r t =>
    obtain ⟨_, k, y⟩ := t h
    exact ⟨_, k.cut (r.sub σ), y⟩

theorem replace (x : R P (A :: Γ) b B) (y : Answer P Γ a A) :
    Answer P Γ (b.inst a) (B.inst a) := by
  obtain ⟨_, g, z⟩ := y
  apply supply x (σ := single a)
  refine ⟨valid z, ?_⟩
  intro i T h
  rw [← inst]
  cases h with
  | zero => rw [inst_ren_succ]; exact ⟨_, g, z⟩
  | succ k => rw [inst_ren_succ]; exact ⟨_, .same, (valid z).vars k⟩

theorem Answer.cut (x : Answer P Γ m T) (r : Red T U) : Answer P Γ m U := by
  obtain ⟨_, h, y⟩ := x
  exact ⟨_, h.cut r, y⟩

theorem Answer.ofOutput (w : Fresh P e) (x : Output P e Γ m T) : Answer P Γ m T := by
  obtain ⟨_, t, y⟩ := x
  exact ⟨_, .trace w t, y⟩

end FrontierResearch.ResidualCall
