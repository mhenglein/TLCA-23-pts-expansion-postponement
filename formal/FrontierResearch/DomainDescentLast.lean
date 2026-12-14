import FrontierResearch.DomainDescentCopy

namespace FrontierResearch.DomainDescent
open Tm Regular
open ContextStep (sh)
open HeadCall (CanType)
open ResidualCall (From)
open NormalTelescope (seven)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q t : S} {A B X V : Tm S}
  {u v a b c d f g m r w x y z : Tm S} {σ τ : Nat → Tm S} {ρ : Nat → Nat} {i j k l : Nat}

theorem shifted (r : Red (sh m) v) (a : Tm S) : v.inst a = v.ren Nat.pred := by
  have g := Thin.through (ρ := id) (τ := fun i => Nat.succ (Nat.pred i)) r
    (by rw [ren_ren, ren_ren]; rfl)
  have q : (v.ren Nat.pred).ren Nat.succ = v := by
    rw [ren_ren]
    rw [Spines.renId] at g
    exact g.symm
  exact (congrArg (fun x : Tm S => x.inst a) q).symm.trans (inst_ren_succ _ _)

theorem restoreLast (r : Red (app (var 0) (sh m)) b) (x : R P (A :: Γ) b B)
    (y : R P Γ a V) (l : Red A V) : CanType P Γ (b.inst a) := by
  obtain ⟨_, rfl, t⟩ := ContextForce.spine r
  obtain ⟨_, _, f, g, _⟩ := Pair.appInv x
  have k := (Pair.varInv f .zero).ren Nat.pred
  rw [Thin.lower] at k
  have u := Thin.drop (valid y) g t
  obtain ⟨_, c, d⟩ := (Conv.trans (Conv.red l).symm (.red k)).join
  obtain ⟨_, _, rfl, i, _⟩ := d.pi_inv
  have z := Has.app (Has.reduce rfl y c) (Has.reduce rfl u i)
  rw [← shifted t a] at z
  exact ⟨_, z⟩

theorem tailSlot (t : From P (slot Γ A b) Δ X g a) :
    ∃ σ, MapTo P .ordinary Γ Δ σ ∧ Red (A.sub σ) X ∧
      Red (b.sub (lift σ)) g ∧ D P Δ a (A.sub σ) := by
  obtain ⟨σ, d, r, w, v⟩ := t
  have j : MapTo P .ordinary (A :: Γ) Δ σ := d
  have p := Subject.reduction (j.vars .zero) v
  change Red (A.ren Nat.succ |>.sub σ) X at r
  change Red ((b.ren (under Nat.succ)).sub (lift σ)) g at w
  rw [sub_ren] at r p w
  have eq : (fun i => lift σ (under Nat.succ i)) = lift (fun i => σ (i+1)) := by
    funext i; cases i <;> rfl
  rw [eq] at w
  exact ⟨_, Regular.tail j, r, w, p⟩

theorem notLast (t : From P (slot Γ A (seven e)) Δ X g a)
    (x : R P (X :: Δ) g B) (y : R P Δ a V) (l : Red X V) : CanType P Δ (g.inst a) := by
  obtain ⟨_, _, _, w, _⟩ := tailSlot t
  rw [seven, sub, sh, sub_ren_succ] at w
  exact restoreLast w x y l

end FrontierResearch.DomainDescent
