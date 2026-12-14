import FrontierResearch.RigidPrefixFinal

namespace FrontierResearch.PendingDomain
open Tm Regular
open RigidPrefix (Accept Fits)
universe u
variable {S : Type u} {P : Spec S} {t : S} {A V : Tm S} {u d f g h m n r w y : Tm S}
  {σ : Nat → Tm S} {i j k l : Nat}

def up (k : Nat) (m : Tm S) := m.ren (fun i => k+i)
def drop (k : Nat) (m : Tm S) := m.ren (fun i => i-k)

theorem dropUp (k : Nat) (m : Tm S) : drop k (up k m) = m := by
  rw [drop, up, ren_ren]
  simp only [Nat.add_sub_cancel_left]
  exact Spines.renId _

theorem fixUp (k : Nat) (h : Red (up k m) n) : up k (drop k n) = n := by
  have g : up k (drop k (up k m)) = up k m := by rw [dropUp]
  have y : n.ren (fun i => k + (i-k)) = n.ren id := by
    apply Thin.through h
    rw [Spines.renId]
    exact (ren_ren _ _ _).symm.trans g
  rw [up, drop, ren_ren, y, Spines.renId]

theorem liftFits (j : Fits P 0 m n) : Fits P k (up k m) (up k n) := by
  unfold up
  rw [ren_as_sub, ren_as_sub]
  exact j.move (by intro i; simp)

theorem restore (h : ∀ {V}, Red A V → Fits P 0 A V) (k : Nat) : Accept P k (up k A) := by
  intro l σ V f r
  have t : (up k A).sub σ = up l A := by
    rw [up, sub_ren]
    have j : (fun i => σ (k+i)) = (fun i => var (S := S) (l+i)) := funext f
    rw [j]
    exact (ren_as_sub _ _).symm
  rw [t] at r ⊢
  have d : Red A (drop l V) := by
    have u : Red (drop l (up l A)) (drop l V) := r.ren _
    rwa [dropUp] at u
  have j := liftFits (k := l) (h d)
  rwa [fixUp l r] at j

theorem expose (w : ¬ Accept P k (up k A)) :
    ∃ V, Red A V ∧ ¬ Fits P 0 A V := by
  apply Classical.byContradiction
  intro h
  exact w (restore (fun r => Classical.byContradiction fun f => h ⟨_, r, f⟩) k)

end FrontierResearch.PendingDomain
