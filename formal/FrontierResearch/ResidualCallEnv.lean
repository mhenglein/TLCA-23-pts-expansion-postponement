import FrontierResearch.ResidualCallResponse

namespace FrontierResearch.ResidualCall
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z : List (Tm S)} {p s : S} {A X T U : Tm S}
  {u v a d g h m r w x y z : Tm S} {ρ : Nat → Nat} {i k l : Nat} {H : Source S}

/-- Z is the context of the original derivation. Γ retains ambient
    variables unused in that derivation. Δ has changed declarations. -/
structure Env (P : Spec S) (H : Source S) (Z Γ Δ : List (Tm S)) (ρ : Nat → Nat) : Prop where
  valid : Valid P .only Δ
  map : MapTo P .ordinary Z Γ (fun i => var (ρ i))
  change : MapTo P .ordinary Γ Δ var
  get : ∀ {i T}, Lookup Z i T → ∃ U, Mark P H Γ (T.ren ρ) U ∧ R P Δ (var (ρ i)) U

theorem Env.sound (w : Env P H Z Γ Δ ρ) (x : R P Z m T) :
    D P Γ (m.ren ρ) (T.ren ρ) := by
  rw [ren_as_sub, ren_as_sub]
  exact transport (Subject.sound x) w.map

theorem Env.older (w : Env P H (A :: Z) Γ Δ ρ) :
    Env P H Z Γ Δ (fun i => ρ (i+1)) where
  valid := w.valid
  map := Regular.tail w.map
  change := w.change
  get h := by
    have g := w.get (.succ h)
    rwa [ren_ren] at g

theorem Env.up (w : Env P H Z Γ Δ ρ) (a : R P Z A (sort p))
    (u : Mark P H Γ (A.ren ρ) X) (x : R P Δ X (sort s)) :
    Env P H (A :: Z) (A.ren ρ :: Γ) (X :: Δ) (under ρ) where
  valid := w.valid.extend x
  map := by
    have k : (fun i => (var (under ρ i) : Tm S)) = lift (fun i => var (ρ i)) := by
      funext i; cases i <;> rfl
    rw [ren_as_sub, k]
    exact extend w.map (transport (Subject.sound a) w.map)
  change := by
    have z : D P Δ (A.ren ρ) (sort p) := by
      simpa only [sub_id, ren] using transport (w.sound a) w.change
    have y := Subject.sound x
    refine ⟨w.change.valid.extend y, ?_⟩
    intro i T l
    rw [sub_id]
    cases l with
    | zero => exact .conv rfl (.start y) (.wk z y) (.symm (.red (u.red.ren _)))
    | succ g =>
      have k := w.change.vars g
      rw [sub_id] at k
      exact .wk k y
  get l := by
    cases l with
    | zero =>
      rw [DependentDomain.raisedEq]
      exact ⟨_, u.wk (w.sound a) (w.sound a), .start x⟩
    | succ g =>
      obtain ⟨_, r, y⟩ := w.get g
      rw [DependentDomain.raisedEq]
      have k := w.map.vars g
      rw [← ren_as_sub] at k
      rcases regular k with ⟨_, z⟩ | ⟨_, d⟩
      · rw [z] at r ⊢
        cases r
        exact ⟨_, .sort, .wk y x⟩
      · exact ⟨_, r.wk d (w.sound a), .wk y x⟩

theorem initial (v : Valid P .only Γ) : Env P H Γ Γ Γ id := by
  have k := reflMap (P := P) (Γ := Γ)
    ⟨fun h => Subject.sound (v.sorts h), fun h => Subject.sound (v.vars h)⟩
  refine ⟨v, k, k, ?_⟩
  intro i T h
  rw [Spines.renId]
  exact ⟨_, .id _, v.vars h⟩

end FrontierResearch.ResidualCall
