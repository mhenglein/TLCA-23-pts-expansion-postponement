import FrontierResearch.ThreeInputs

namespace FrontierResearch.ThreeInputs
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules closedRen anywhere arrSub)
open NormalReturn (arr arrRen)
open ClosedReturn (H identity body)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e t : S} {L : Tm S}
  {v a b f g h r x y : Tm S} {σ : Nat → Tm S} {ρ : Nat → Nat} {j k l : Nat}

theorem familySub (e : S) (L f b : Tm S) (σ : Nat → Tm S) :
    (family e L f b).sub σ = family e (L.sub σ) (f.sub σ) (b.sub σ) := by
  simp only [family, H, body, sh, sub, sub_ren_succ, lift, arrSub]
  rfl

theorem familyRen (e : S) (L f b : Tm S) (ρ : Nat → Nat) :
    (family e L f b).ren ρ = family e (L.ren ρ) (f.ren ρ) (b.ren ρ) := by
  simp only [ren_as_sub, familySub]

theorem headAt (x : R P Γ g (headType e)) (l : R P Γ L (sort e))
    (y : R P Γ f (arr L (sort e))) (t : R P Γ b L) :
    R P Γ (spine g L f b) (family e L f b) := by
  have k := Has.app x l
  rw [inst, sub, arrSub, sub, sub, sub, familySub] at k
  change R P Γ (app g L) (pi (arr L (sort e)) (pi (sh L)
    (family e (sh (sh L)) (var 1) (var 0)))) at k
  have j := Has.app k y
  rw [inst, sub, familySub] at j
  unfold sh at j
  rw [sub_ren_succ, ← inst, inst_ren_succ] at j
  have a := Has.app j t
  rw [inst, familySub] at a
  change R P Γ _ (family e ((sh L).inst b) ((sh f).inst b) b) at a
  unfold sh at a
  rw [inst_ren_succ, inst_ren_succ] at a
  exact a

theorem headed (r : Rules P e) (l : R P Γ L (sort e))
    (y : R P Γ f (arr L (sort e))) (t : R P Γ b L) :
    R P (headType e :: Γ) (spine (var 0) (sh L) (sh f) (sh b))
      (family e (sh L) (sh f) (sh b)) := by
  have k := anywhere (fixedHead r) (valid l)
  have h := Has.start k
  rw [closedRen (fixedHead r)] at h
  have v := Has.wk y k
  rw [arrRen] at v
  exact headAt h (.wk l k) v (.wk t k)

theorem apply (r : Rules P e) (x : R P Γ g (family e L f b)) :
    R P Γ (app g (identity e)) (spine (identity e) (arr L (sort e)) f b) := by
  have k := Has.app x (anywhere (ClosedReturn.fixed r).2.2.2 (valid x))
  rw [ClosedReturn.expose] at k
  exact k

end FrontierResearch.ThreeInputs
