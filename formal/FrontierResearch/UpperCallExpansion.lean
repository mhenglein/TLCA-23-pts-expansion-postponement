import FrontierResearch.UpperCall

namespace FrontierResearch.UpperCall
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules Plus)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q s : S} {A B X T : Tm S}
  {a c d g h m r x y z : Tm S} {σ : Nat → Tm S} {i j k l : Nat}

structure ExpandMap (P : Spec S) (Γ Δ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  valid : Valid P .only Δ
  lookup : ∀ {i A}, Lookup Γ i A → Expansion P Δ (σ i) (A.sub σ)

theorem Expansion.wk (u : Expansion P Γ m T) (x : R P Γ X (sort s)) :
    Expansion P (X :: Γ) (sh m) (sh T) := by
  obtain ⟨_, _, l, k, d, g⟩ := u
  refine ⟨_, _, l.ren _, k.ren _, .wk d x, ?_⟩
  rcases g with ⟨_, rfl⟩ | ⟨_, a⟩
  · exact .inl ⟨_, rfl⟩
  exact .inr ⟨_, .wk a x⟩

theorem ExpandMap.tail (v : ExpandMap P (A :: Γ) Δ σ) :
    ExpandMap P Γ Δ (fun i => σ (i+1)) :=
  ⟨v.valid, fun h => by
    have d := v.lookup (.succ h)
    rwa [sub_ren] at d⟩

theorem ExpandMap.up (v : ExpandMap P Γ Δ σ) (x : R P Δ X (sort s)) (k : Red X (A.sub σ)) :
    ExpandMap P (A :: Γ) (X :: Δ) (lift σ) where
  valid := v.valid.extend x
  lookup h := by
    cases h with
    | zero =>
      rw [sub_ren_succ]
      exact ⟨_, _, .refl, k.ren _, .start x, .inr ⟨_, .wk x x⟩⟩
    | succ l =>
      rw [sub_ren_succ]
      exact (v.lookup l).wk x

theorem ExpandMap.identity (v : Valid P .only Γ) : ExpandMap P Γ Γ var where
  valid := v
  lookup h := by
    obtain ⟨_, x⟩ := FailedReturn.assigned v h
    rw [sub_id]
    exact ⟨_, _, .refl, .refl, v.vars h, .inr ⟨_, x⟩⟩

theorem expand (r : Rules P e) (d : Plus P Γ m T) (v : ExpandMap P Γ Δ σ) :
    Expansion P Δ (m.sub σ) (T.sub σ) := by
  induction d generalizing Δ σ with
  | ax h => exact ⟨_, _, .refl, .refl, v.valid.sorts h, .inl ⟨_, rfl⟩⟩
  | start => exact v.lookup .zero
  | wk _ _ i _ => rw [sh, sh, sub_ren, sub_ren]; exact i v.tail
  | prod _ _ rule i j =>
    obtain ⟨_, h, x⟩ := (i v).sorted
    obtain ⟨_, k, y⟩ := (j (v.up x h)).sorted
    exact ⟨_, _, .pi h k, .refl, .prod x y rule, .inl ⟨_, rfl⟩⟩
  | abs _ _ rule _ i j l =>
    obtain ⟨_, h, x⟩ := (i v).sorted
    obtain ⟨_, k, y⟩ := (j (v.up x h)).sorted
    obtain ⟨_, p, g⟩ := (l (v.up x h)).atType r y (Conv.red k).symm
    have a := Has.prod x y rule
    exact ⟨_, _, .lam h p, .pi h k, .abs g a, .inr ⟨_, a⟩⟩
  | @app _ _ _ A B _ _ _ _ _ rule _ _ i j l u =>
    obtain ⟨_, h, x⟩ := (i v).sorted
    obtain ⟨_, k, y⟩ := (j (v.up x h)).sorted
    have a := Has.prod x y rule
    obtain ⟨_, p, g⟩ := (l v).atType r a (Conv.red (.pi h k)).symm
    obtain ⟨_, q, z⟩ := (u v).atType r x (Conv.red h).symm
    rw [sub_inst]
    exact ⟨_, _, .app p q, (k.sub _).trans (Root.arg _ q), .app g z,
      .inr ⟨_, instantiate y z⟩⟩
  | conv _ _ c i j =>
    obtain ⟨_, h, x⟩ := (j v).sorted
    obtain ⟨_, p, g⟩ := (i v).atType r x ((convSub c _).trans (Conv.red h).symm)
    exact ⟨_, _, p, h, g, .inr ⟨_, x⟩⟩

theorem expanded (r : Rules P e) (v : Valid P .only Γ) (d : D P Γ m T) :
    Expansion P Γ m T := by
  have g := expand r (NormalTelescope.enrich d) (ExpandMap.identity v)
  rwa [sub_id, sub_id] at g

end FrontierResearch.UpperCall
