import FrontierResearch.VisibleArgumentFinal

namespace FrontierResearch.AppliedHole
open Tm Regular
open ContextStep (sh)
open Loop (Term s)
open SupplyReturn (Raised)
variable {B C X Y f g b c a d m n t p u v : Term} {σ τ : Nat → Term} {ρ : Nat → Nat}
  {i j : Nat} {F G : Term → Prop}

def arrow : Term := pi s s

variable {o : Term}

def constant (o b : Term) : Term := lam s (sh (app b o))

theorem constantSub (o b : Term) (σ : Nat → Term) :
    (constant o b).sub σ = constant (o.sub σ) (b.sub σ) := by
  unfold constant sh
  rw [sub, sub_ren_succ]
  rfl

theorem constantRen (o b : Term) (ρ : Nat → Nat) :
    (constant o b).ren ρ = constant (o.ren ρ) (b.ren ρ) := by
  simp only [ren_as_sub, constantSub]

theorem constantRed (o : Term) (v : Red m n) : Red (constant o m) (constant o n) :=
  .lam .refl ((Red.app v .refl).ren _)

/-- Arbitrary cuts and replacement by a constant function at a protected input. -/
inductive Trim : (Term → Prop) → Term → Term → Term → Prop where
  | cut {F : Term → Prop} {o : Term} {m : Term} : Trim F o m s
  | point {F : Term → Prop} {o m : Term} : Trim F o m o
  | tree {F : Term → Prop} {o : Term} {m : Term} : Trim F o m arrow
  | wrap {F : Term → Prop} {o : Term} {m : Term} : F m → Trim F o m (constant o m)
  | var {F : Term → Prop} {o : Term} {i : Nat} : Trim F o (Tm.var i) (Tm.var i)
  | app {F : Term → Prop} {o : Term} {f a g b : Term} :
      Trim F o f g → Trim F o a b → Trim F o (Tm.app f a) (Tm.app g b)
  | lam {F : Term → Prop} {o : Term} {X b Y c : Term} :
      Trim F o X Y → Trim (Raised F) (sh o) b c → Trim F o (Tm.lam X b) (Tm.lam Y c)
  | pi {F : Term → Prop} {o : Term} {X B Y C : Term} :
      Trim F o X Y → Trim (Raised F) (sh o) B C → Trim F o (Tm.pi X B) (Tm.pi Y C)

theorem Trim.same (m : Term) : Trim F o m m := by
  induction m generalizing F o with
  | var => exact .var
  | sort => exact .cut
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j

theorem Trim.ren (v : Trim F o m n) (u : ∀ x, F x → G (x.ren ρ)) :
    Trim G (o.ren ρ) (m.ren ρ) (n.ren ρ) := by
  induction v generalizing ρ G with
  | var => exact .var
  | cut => exact .cut
  | point => exact .point
  | tree => exact .tree
  | wrap h => rw [constantRen]; exact .wrap (u _ h)
  | app _ _ i j => exact .app (i u) (j u)
  | lam _ _ i j =>
    have a := j (DependentDomain.raisedRen u)
    unfold sh at a
    rw [ren_ren] at a
    exact .lam (i u) (by rw [sh, ren_ren]; exact a)
  | pi _ _ i j =>
    have a := j (DependentDomain.raisedRen u)
    unfold sh at a
    rw [ren_ren] at a
    exact .pi (i u) (by rw [sh, ren_ren]; exact a)

theorem Trim.up (v : Trim F o m n) : Trim (Raised F) (sh o) (sh m) (sh n) :=
  v.ren (fun _ h => ⟨_, h, rfl⟩)

theorem Trim.sub (v : Trim F o m n) (p : ∀ x, F x → G (x.sub σ))
    (h : ∀ i, Trim G (o.sub τ) (σ i) (τ i)) (e : ∀ x, F x → x.sub σ = x.sub τ) :
    Trim G (o.sub τ) (m.sub σ) (n.sub τ) := by
  have up {σ τ : Nat → Term} {G} {o : Term} (d : ∀ i, Trim G (o.sub τ) (σ i) (τ i)) :
      ∀ i, Trim (Raised G) ((sh o).sub (lift τ)) (lift σ i) (lift τ i) := by
    rintro (_|i)
    · exact .var
    rw [sh, sub_ren_succ]
    exact (d i).up
  have eq {σ τ : Nat → Term} {F : Term → Prop} (d : ∀ x, F x → x.sub σ = x.sub τ) :
      ∀ x, Raised F x → x.sub (lift σ) = x.sub (lift τ) := by
    rintro _ ⟨_, y, rfl⟩
    unfold sh
    rw [sub_ren_succ, sub_ren_succ, d _ y]
  induction v generalizing σ τ G with
  | var => exact h _
  | cut => exact .cut
  | point => exact .point
  | tree => exact .tree
  | wrap u => rw [constantSub, ← e _ u]; exact .wrap (p _ u)
  | app _ _ i j => exact .app (i p h e) (j p h e)
  | lam _ _ i j => exact .lam (i p h e) (by
      have t := j (DependentDomain.raisedMap p) (up h) (eq e)
      rwa [sh, sub_ren_succ] at t)
  | pi _ _ i j => exact .pi (i p h e) (by
      have t := j (DependentDomain.raisedMap p) (up h) (eq e)
      rwa [sh, sub_ren_succ] at t)

theorem Trim.inst (v : Trim (Raised F) (sh o) m n) (w : Trim F o a b) : Trim F o (m.inst a) (n.inst b) := by
  have p := v.sub (G := F) (σ := single a) (τ := single b)
  rw [← Tm.inst, inst_ren_succ] at p
  apply p
  · rintro _ ⟨_, y, rfl⟩
    rwa [← Tm.inst, inst_ren_succ]
  · rintro (_|i)
    · exact w
    exact .var
  · rintro _ ⟨_, _, rfl⟩
    rw [← Tm.inst, ← Tm.inst, inst_ren_succ, inst_ren_succ]

end FrontierResearch.AppliedHole
