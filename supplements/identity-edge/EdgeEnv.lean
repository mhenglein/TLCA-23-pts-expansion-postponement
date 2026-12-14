import EdgeLower

namespace FrontierResearch.IdentityEdge
open Tm Regular Root Spines Alternating Pivotal
open FirstGap (Upper Lower)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M : Pool S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {X Y A B T U f d k i m : Tm S} {xs : List (Tm S)}
open ContextStep (sh)
open NormalTelescope (Plus enrich)
variable {σ : Nat → Tm S} {b : Tm S} {o : S}

/-- Substitute lower arguments at the exact ordinary declarations.
    The target context has R-valid declarations. -/
structure Args (P : Spec S) (Γ Δ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  ok : Valid P .only Δ
  vars : ∀ {j T}, Lookup Γ j T → Lower P Δ (σ j) (T.sub σ)

theorem Args.ordinary (a : Args P Γ Δ σ) : MapTo P .ordinary Γ Δ σ where
  valid := ⟨fun x => Subject.sound (a.ok.sorts x), fun x => Subject.sound (a.ok.vars x)⟩
  vars x := (openLow P (a.vars x)).1

theorem Args.move {Ξ : List (Tm S)} (a : Args P Γ Δ σ) (w : Future P Δ Ξ ρ) :
    Args P Γ Ξ (fun i => (σ i).ren ρ) where
  ok := w.valid
  vars h := by
    rw [← ren_sub]
    have y := openLow P (a.vars h)
    obtain ⟨_, z⟩ := y.2.1
    exact close P ⟨w.ordinary y.1, ⟨_, w.ordinary z⟩, y.2.2.move w⟩

theorem Args.tail (a : Args P (A :: Γ) Δ σ) :
    Args P Γ Δ (fun i => σ (i+1)) where
  ok := a.ok
  vars h := by
    have y := a.vars (.succ h)
    rwa [sub_ren] at y

theorem Args.up (a : Args P Γ Δ σ) (u : D P Γ A (sort s))
    (q : Red (A.sub σ) X) (x : R P Δ X (sort t)) :
    Args P (A :: Γ) (X :: Δ) (lift σ) where
  ok := a.ok.extend x
  vars h := by
    have w := weaken a.ok x
    cases h with
    | zero =>
      rw [sub_ren_succ]
      exact convertLow (varLower (.start x) (Subject.sound (.wk x x)))
        (w.ordinary (transport u a.ordinary)) (.symm (.red (q.ren Nat.succ)))
    | succ l =>
      rw [sub_ren_succ]
      have v := (a.move w).vars l
      rw [← ren_sub] at v
      exact v

def plug (σ : Nat → Tm S) (m : Tm S) := fun i => (lift σ i).inst m

theorem plugged (b m : Tm S) (σ : Nat → Tm S) :
    b.sub (plug σ m) = (b.sub (lift σ)).inst m := by
  rw [inst, sub_sub]
  rfl

theorem Args.add (a : Args P Γ Δ σ) (l : Lower P Δ m (A.sub σ)) :
    Args P (A :: Γ) Δ (plug σ m) where
  ok := a.ok
  vars h := by
    cases h with
    | zero =>
      rw [plugged, sub_ren_succ, inst_ren_succ]
      exact l
    | succ j =>
      rw [plugged, sub_ren_succ, inst_ren_succ]
      simp only [plug, lift, inst_ren_succ]
      exact a.vars j

def Ready (P : Spec S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∀ ⦃Δ σ⦄, Args P Γ Δ σ → Test P (Lower P) Δ (m.sub σ) (T.sub σ)

theorem Ready.safe (g : Ready P Γ m T) (a : Args P Γ Δ σ) :
    Safe P (Lower P) Δ (m.sub σ) (T.sub σ) := by
  intro Ξ ρ w
  rw [ren_sub, ren_sub]
  exact g (a.move w)

theorem Ready.sorted (g : Ready P Γ A (sort s)) (a : Args P Γ Δ σ) (d : Red (A.sub σ) X) :
    ∃ Y, Red X Y ∧ R P Δ Y (sort s) := by
  obtain ⟨_, _, q, z, h⟩ := (g a).empty d
  change Red (sort s) _ at z
  cases z.fromSort
  exact ⟨_, q, h⟩

theorem Ready.good (g : Ready P Γ A (sort s)) (a : Args P Γ Δ σ) :
    GoodType P Δ (A.sub σ) := by
  intro Ξ ρ w V p
  rw [ren_sub] at p
  obtain ⟨_, q, h⟩ := g.sorted (a.move w) p
  exact ⟨_, _, q, h⟩

end FrontierResearch.IdentityEdge
