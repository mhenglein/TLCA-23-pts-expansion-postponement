import FrontierResearch.FreshApplied

namespace FrontierResearch.FreshApplied
open Tm Regular
open ContextStep (sh)
universe u
variable {S : Type u} {e p r : S} {B C X Y f g b c a m n z w : Tm S} {σ τ : Nat → Tm S}
  {ρ : Nat → Nat} {i j k : Nat}

def arrow (e : S) := pi (sort e) (sort e)
def constant (e : S) (b : Tm S) := lam (sort e) (sh (app b (sort e)))
def atVar (b : Tm S) := app (sh b) (var 0)

theorem atVarInst (m a : Tm S) : (atVar m).inst a = app m a := by
  change app ((sh m).inst a) a = _
  rw [sh, inst_ren_succ]

theorem atVarSub (m : Tm S) (σ : Nat → Tm S) :
    (atVar m).sub (lift σ) = atVar (m.sub σ) := by
  rw [atVar, sub, sh, sub_ren_succ]
  rfl

theorem atVarRen (m : Tm S) (ρ : Nat → Nat) :
    (atVar m).ren (under ρ) = atVar (m.ren ρ) := by
  rw [atVar, ren, sh, ren_ren, atVar, sh, ren_ren]
  rfl

/-- The last rule records enough of the left application to absorb
    reductions under the new lambda. No typing is assumed. -/
inductive Mask (e : S) : Tm S → Tm S → Prop where
  | cut {m : Tm S} : Mask e m (sort e)
  | tree {m : Tm S} : Mask e m (arrow e)
  | var {i : Nat} : Mask e (Tm.var i) (Tm.var i)
  | sort {p : S} : Mask e (Tm.sort p) (Tm.sort p)
  | app {f g a b : Tm S} : Mask e f g → Mask e a b → Mask e (app f a) (app g b)
  | lam {X b Y c : Tm S} : Mask e X Y → Mask e b c → Mask e (lam X b) (lam Y c)
  | pi {X B Y C : Tm S} : Mask e X Y → Mask e B C → Mask e (pi X B) (pi Y C)
  | eta {m n c : Tm S} : Red (atVar m) n → Mask e n c → Mask e m (lam (sort e) c)

theorem Mask.same (m : Tm S) : Mask e m m := by
  induction m with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j

theorem Mask.wrap (m : Tm S) : Mask e m (constant e m) :=
  .eta .refl (.app (.same _) .cut)

theorem Mask.ren (h : Mask e m n) (ρ : Nat → Nat) : Mask e (m.ren ρ) (n.ren ρ) := by
  induction h generalizing ρ with
  | var => exact .var
  | sort => exact .sort
  | cut => exact .cut
  | tree => exact .tree
  | app _ _ i j => exact .app (i ρ) (j ρ)
  | lam _ _ i j => exact .lam (i ρ) (j _)
  | pi _ _ i j => exact .pi (i ρ) (j _)
  | eta r _ j =>
    have k := r.ren (under ρ)
    rw [atVarRen] at k
    exact .eta k (j _)

theorem Mask.sub (h : Mask e m n) (w : ∀ i, Mask e (σ i) (τ i)) :
    Mask e (m.sub σ) (n.sub τ) := by
  have up {σ τ : Nat → Tm S} (z : ∀ i, Mask e (σ i) (τ i)) :
      ∀ i, Mask e (lift σ i) (lift τ i) := by
    rintro (_|i)
    · exact .var
    exact (z i).ren _
  induction h generalizing σ τ with
  | var => exact w _
  | sort => exact .sort
  | cut => exact .cut
  | tree => exact .tree
  | app _ _ i j => exact .app (i w) (j w)
  | lam _ _ i j => exact .lam (i w) (j (up w))
  | pi _ _ i j => exact .pi (i w) (j (up w))
  | eta r _ j =>
    have k := r.sub (lift σ)
    rw [atVarSub] at k
    exact .eta k (j (up w))

theorem Mask.inst (h : Mask e m n) (w : Mask e a b) : Mask e (m.inst a) (n.inst b) := by
  apply h.sub
  rintro (_|i)
  · exact w
  exact .var

end FrontierResearch.FreshApplied
