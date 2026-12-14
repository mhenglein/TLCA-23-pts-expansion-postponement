import FrontierResearch.FreshAppliedBackward

namespace FrontierResearch.FreshApplied
open Tm Regular
open ContextStep (sh)
open SupplyReturn (Raised)
universe u
variable {S : Type u} {e p : S} {B C X Y f g b c a d m n w : Tm S} {σ τ : Nat → Tm S}
  {ρ : Nat → Nat} {i j : Nat} {F G : Tm S → Prop}

theorem constantSub (b : Tm S) (σ : Nat → Tm S) :
    (constant e b).sub σ = constant e (b.sub σ) := by
  unfold constant sh
  rw [sub, sub_ren_succ]
  rfl

theorem constantRen (b : Tm S) (ρ : Nat → Nat) :
    (constant e b).ren ρ = constant e (b.ren ρ) := by
  rw [ren_as_sub, constantSub, ← ren_as_sub]

theorem constantRed (v : Red m n) : Red (constant e m) (constant e n) :=
  .lam .refl ((Red.app v .refl).ren _)

/-- Arbitrary cuts and replacement by a constant function at a protected input. -/
inductive Trim (e : S) : (Tm S → Prop) → Tm S → Tm S → Prop where
  | cut {F : Tm S → Prop} {m : Tm S} : Trim e F m (sort e)
  | sort {F : Tm S → Prop} {p : S} : Trim e F (Tm.sort p) (Tm.sort p)
  | tree {F : Tm S → Prop} {m : Tm S} : Trim e F m (arrow e)
  | wrap {F : Tm S → Prop} {m : Tm S} : F m → Trim e F m (constant e m)
  | var {F : Tm S → Prop} {i : Nat} : Trim e F (Tm.var i) (Tm.var i)
  | app {F : Tm S → Prop} {f a g b : Tm S} :
      Trim e F f g → Trim e F a b → Trim e F (Tm.app f a) (Tm.app g b)
  | lam {F : Tm S → Prop} {X b Y c : Tm S} :
      Trim e F X Y → Trim e (Raised F) b c → Trim e F (Tm.lam X b) (Tm.lam Y c)
  | pi {F : Tm S → Prop} {X B Y C : Tm S} :
      Trim e F X Y → Trim e (Raised F) B C → Trim e F (Tm.pi X B) (Tm.pi Y C)

theorem Trim.same (m : Tm S) : Trim e F m m := by
  induction m generalizing F with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j

theorem Trim.ren (v : Trim e F m n) (u : ∀ x, F x → G (x.ren ρ)) :
    Trim e G (m.ren ρ) (n.ren ρ) := by
  induction v generalizing ρ G with
  | var => exact .var
  | cut => exact .cut
  | sort => exact .sort
  | tree => exact .tree
  | wrap h => rw [constantRen]; exact .wrap (u _ h)
  | app _ _ i j => exact .app (i u) (j u)
  | lam _ _ i j => exact .lam (i u) (j (DependentDomain.raisedRen u))
  | pi _ _ i j => exact .pi (i u) (j (DependentDomain.raisedRen u))

theorem Trim.up (v : Trim e F m n) : Trim e (Raised F) (sh m) (sh n) :=
  v.ren (fun _ h => ⟨_, h, rfl⟩)

theorem Trim.sub (v : Trim e F m n) (p : ∀ x, F x → G (x.sub σ))
    (h : ∀ i, Trim e G (σ i) (τ i)) (eqr : ∀ x, F x → x.sub σ = x.sub τ) :
    Trim e G (m.sub σ) (n.sub τ) := by
  have up {σ τ : Nat → Tm S} {G} (d : ∀ i, Trim e G (σ i) (τ i)) :
      ∀ i, Trim e (Raised G) (lift σ i) (lift τ i) := by
    rintro (_|i)
    · exact .var
    exact (d i).up
  have eq {σ τ : Nat → Tm S} {F : Tm S → Prop} (d : ∀ x, F x → x.sub σ = x.sub τ) :
      ∀ x, Raised F x → x.sub (lift σ) = x.sub (lift τ) := by
    rintro _ ⟨_, y, rfl⟩
    unfold sh
    rw [sub_ren_succ, sub_ren_succ, d _ y]
  induction v generalizing σ τ G with
  | var => exact h _
  | cut => exact .cut
  | sort => exact .sort
  | tree => exact .tree
  | wrap u => rw [constantSub, ← eqr _ u]; exact .wrap (p _ u)
  | app _ _ i j => exact .app (i p h eqr) (j p h eqr)
  | lam _ _ i j => exact .lam (i p h eqr) (j (DependentDomain.raisedMap p) (up h) (eq eqr))
  | pi _ _ i j => exact .pi (i p h eqr) (j (DependentDomain.raisedMap p) (up h) (eq eqr))

theorem Trim.inst (v : Trim e (Raised F) m n) (w : Trim e F a b) : Trim e F (m.inst a) (n.inst b) := by
  apply v.sub
  · rintro _ ⟨_, y, rfl⟩
    rwa [← Tm.inst, inst_ren_succ]
  · rintro (_|i)
    · exact w
    exact .var
  · rintro _ ⟨_, _, rfl⟩
    rw [← Tm.inst, ← Tm.inst, inst_ren_succ, inst_ren_succ]

theorem Trim.mask (h : Trim e F m n) : Mask e m n := by
  induction h with
  | var => exact .var
  | sort => exact .sort
  | cut => exact .cut
  | tree => exact .tree
  | wrap => exact .wrap _
  | app _ _ i j => exact .app i j
  | pi _ _ i j => exact .pi i j
  | lam _ _ i j => exact .lam i j

end FrontierResearch.FreshApplied
