import FrontierResearch.SupplyReturnLayer

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalReturn (one)
open NormalTelescope (prod tail)

/-- A normal source only has new redexes at direct calls.
    Therefore the restricted translation computes one complete development. -/
theorem layerDev (v : ∀ i, NF (σ i)) (n : NF m) :
    layer σ m = dev (m.sub σ) := by
  induction n generalizing σ with
  | @var i => exact ((v i).frozen (Par.id _).triangle.red).symm
  | sort => rfl
  | lam _ _ j k | pi _ _ j k => simp only [layer, sub, dev, j v, k (liftNF v)]
  | @app f a _ _ p j k =>
    rw [layer, sub, k v]
    cases f with
    | var i =>
      have q := (v i).frozen (Par.id _).triangle.red
      rw [layer, sub]
      cases eq : σ i <;> rw [eq] at q
      · rfl
      · rfl
      · rw [NormalReturn.devApp (by intro _ _ e; cases e), q]; rfl
      · rw [dev, (Tm.lam.inj q).2]; rfl
      · rw [NormalReturn.devApp (by intro _ _ e; cases e), q]; rfl
    | lam => exact (p rfl).elim
    | _ => rw [j v]; rfl

theorem layerCall (v : ∀ i, NF (σ i)) (x : R P Γ (layer σ f) (pi A B))
    (y : R P Γ a A) : R P Γ (NormalReturn.call (direct f) (layer σ f) a) (B.inst a) := by
  cases f with
  | var i =>
    rw [layer] at x ⊢
    have n := v i
    cases eq : σ i <;> rw [eq] at n x
    case lam =>
      cases n with
      | lam l _ =>
        obtain ⟨_, _, t, d, _⟩ := Repair.generation x
        obtain ⟨_, _, e, g, c⟩ := t.pi_inv
        cases e
        cases l.frozen g
        exact .reduce rfl (instantiate d y) (c.sub (single a))
    all_goals exact .app x y
  | _ => exact .app x y

structure LayerMap (P : Spec S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  valid : Valid P .only Γ
  nf : ∀ j, NF (σ j)
  vars : ∀ {i T}, Lookup Z i T → R P Γ (σ i) (layer σ T)

theorem LayerMap.extend (d : LayerMap P Z Γ σ) (x : R P Γ (layer σ A) (sort s)) :
    LayerMap P (A :: Z) (layer σ A :: Γ) (lift σ) where
  valid := d.valid.extend x
  nf := liftNF d.nf
  vars g := by
    cases g with
    | zero => rw [← layerShift]; exact .start x
    | succ h => rw [← layerShift]; exact .wk (d.vars h) x

theorem layerTail (σ : Nat → Tm S) (m : Tm S) :
    layer σ (m.ren Nat.succ) = layer (tail σ) m := by
  have e := layerRen m (ρ := Nat.succ) (σ := tail σ) (τ := σ) (ψ := id)
    (fun _ => Spines.renId _)
  rw [Spines.renId] at e
  exact e.symm

theorem LayerMap.tail (d : LayerMap P (A :: Z) Γ σ) : LayerMap P Z Γ (tail σ) where
  valid := d.valid
  nf i := d.nf (i+1)
  vars g := by have h := d.vars (.succ g); rwa [layerTail] at h

theorem layerTyped (x : R P Z m T) (d : LayerMap P Z Γ σ) :
    R P Γ (layer σ m) (layer σ T) := by
  induction x generalizing Γ σ with
  | ax h => exact d.valid.sorts h
  | start => exact d.vars .zero
  | wk _ _ i _ => rw [layerTail, layerTail]; exact i d.tail
  | prod _ _ r i j => exact .prod (i d) (j (d.extend (i d))) r
  | abs _ _ i j =>
    obtain ⟨_, h⟩ := domain (j d)
    exact .abs (i (d.extend h)) (j d)
  | @app Γ f a A B _ _ i j =>
    apply Has.reduce rfl _ (layerPlug σ B a)
    exact layerCall d.nf (i d) (j d)
  | reduce _ _ r i => exact .reduce rfl (i d) (layerMono σ r)
  | conv h => cases h

end FrontierResearch.SupplyReturn
