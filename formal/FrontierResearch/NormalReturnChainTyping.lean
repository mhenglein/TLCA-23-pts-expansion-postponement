import FrontierResearch.NormalReturnChain

namespace FrontierResearch.NormalReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A B T L b m n f g a c : Tm S} {s : S}
  {k l : Nat → Bool} {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat}
open SortWitness (NoPi)
open Demand (Uses)

/-- For a marked spine, retain the sort of its exact assignment. -/
def Track (P : Spec S) (Γ : List (Tm S)) (f T : Tm S) :=
  Fits f T ∧ ∃ s, R P Γ T (sort s)

structure ChainEnv (P : Spec S) (Γ Δ : List (Tm S)) (k : Nat → Bool)
    (σ : Nat → Tm S) : Prop where
  valid : Valid P .only Δ
  vars : ∀ {i A}, Lookup Γ i A → R P Δ (σ i) (tr k σ A)
  track : ∀ {i A}, Lookup Γ i A → k i = true → Track P Δ (σ i) (tr k σ A)

theorem ChainEnv.extend (v : ChainEnv P Γ Δ k σ) (d : R P Δ (tr k σ A) (sort s)) :
    ChainEnv P (A :: Γ) (tr k σ A :: Δ) (up k) (lift σ) where
  valid := v.valid.extend d
  vars h := by
    cases h with
    | zero => rw [← shift]; exact .start d
    | succ h => rw [← shift]; exact .wk (v.vars h) d
  track h e := by
    cases h with
    | zero => cases e
    | succ h =>
      obtain ⟨x, _, y⟩ := v.track h e
      rw [← shift]
      exact ⟨x.rename _, _, .wk y d⟩

theorem ChainEnv.tail (v : ChainEnv P (A :: Γ) Δ k σ) :
    ChainEnv P Γ Δ (fun i => k (i+1)) (fun i => σ (i+1)) where
  valid := v.valid
  vars h := by
    have x := v.vars (.succ h)
    rwa [weaken] at x
  track h e := by
    have x := v.track (.succ h) e
    rwa [weaken] at x

theorem chainTyped (d : R P Γ m T) (v : ChainEnv P Γ Δ k σ) :
    R P Δ (tr k σ m) (tr k σ T) ∧
      (marked k m = true → Track P Δ (tr k σ m) (tr k σ T)) := by
  induction d generalizing Δ k σ with
  | ax h => exact ⟨v.valid.sorts h, by intro e; cases e⟩
  | start => exact ⟨v.vars .zero, v.track .zero⟩
  | @wk Γ m T _ _ _ _ i _ =>
    rw [weaken, weaken, ← markedRen m (ρ := Nat.succ) (k := fun n => k (n+1))
      (l := k) (fun _ => rfl)]
    exact i v.tail
  | prod _ _ r i j =>
    have x := (i v).1
    exact ⟨.prod x (j (v.extend x)).1 r, by intro e; cases e⟩
  | abs _ _ i j =>
    have y := (j v).1
    obtain ⟨_, h⟩ := domain y
    exact ⟨.abs (i (v.extend h)).1 y, by intro e; cases e⟩
  | @app Γ f a A B _ _ i j =>
    obtain ⟨x, h⟩ := i v
    have y := (j v).1
    have r := plug k σ B a
    rw [tr, marked]
    cases e : marked k f with
    | false => exact ⟨.reduce rfl (.app x y) r, by intro z; cases z⟩
    | true =>
      obtain ⟨t, _, g⟩ := h e
      refine ⟨.reduce rfl (chainCall t g x y) r, ?_⟩
      intro _
      obtain ⟨U, w, c⟩ := t.tail
      obtain ⟨_, b'⟩ := codomain g
      have u := instantiate b' y
      change tr (up k) (lift σ) B = U.ren Nat.succ at w
      change R P Δ ((tr (up k) (lift σ) B).inst (tr k σ a)) _ at u
      rw [w, inst_ren_succ] at r u
      rw [c.normal.frozen r]
      exact ⟨.rest c, _, u⟩
  | reduce _ _ r i =>
    obtain ⟨x, h⟩ := i v
    have q := reduce k σ r
    refine ⟨.reduce rfl x q, fun z => ?_⟩
    rw [(h z).1.normal.frozen q]
    exact h z
  | conv h => cases h

theorem chainSingle (x : R P Γ a A) (h : Fits a A) (g : R P Γ A (sort s)) :
    ChainEnv P (A :: Γ) Γ one (single a) where
  valid := valid x
  vars y := by
    cases y with
    | zero => rw [beneath]; exact x
    | succ u => rw [beneath]; exact (valid x).vars u
  track y e := by
    cases y with
    | zero => rw [beneath]; exact ⟨h, _, g⟩
    | succ => cases e

end FrontierResearch.NormalReturn
