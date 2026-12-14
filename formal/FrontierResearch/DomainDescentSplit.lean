import FrontierResearch.DomainDescentLast

namespace FrontierResearch.DomainDescent
open Tm Regular
open NormalTelescope (Tel prod abs seven sevenNF)
open HeadCall (CanType)
open FreshApplied (Fresh)
open ActualIdentity (ident Crossing old)
open ResidualCall (Source Block Answer Fits)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p q s t o : S}
  {A B C L X V : Tm S} {u v a b d f g h m n r w x y z : Tm S} {σ : Nat → Tm S} {j k l : Nat}
  {H : Source S}

open ExtraArgument.Fixed (NF NonLam Passive)

theorem earlier (z : Tel P (Δ ++ A :: Γ)) : NF A ∧ ∃ s, R P Γ A (sort s) := by
  induction Δ with
  | nil => cases z with | cons _ v x => exact ⟨v, _, x⟩
  | cons _ _ i => cases z with | cons k _ _ => exact i k

theorem active (y : R P Γ A (sort s)) (n : NF A) (k : ¬ NF (A.sub σ)) :
    ∃ i, i < Γ.length ∧ ¬ (NF (σ i) ∧ NonLam (σ i)) := by
  apply Classical.byContradiction
  intro h
  let τ := fun i => if i < Γ.length then σ i else var i
  have g : Passive τ := by
    intro i
    unfold τ
    split
    · exact Classical.byContradiction fun u => h ⟨_, ‹_›, u⟩
    · exact ⟨.var, fun z => by cases z⟩
  apply k
  rw [NormalTelescope.scope y σ τ (fun i t => (if_pos t).symm)]
  exact n.sub g

/-- Δ is the unconsumed part of the original telescope, newest first.
    Ξ is the context after specialization. The selected declaration
    itself is A in the earlier context Γ. -/
def Split (P : Spec S) (e : S) (Z : List (Tm S)) (H : Source S) :=
  ∃ Γ A Δ Ξ σ L b a B V p, Z = Δ ++ A :: Γ ∧ Δ ≠ [] ∧
    H = slot Γ A (abs Δ (seven e)) ∧ MapTo P .ordinary Γ Ξ σ ∧
    Red (A.sub σ) L ∧ Red ((abs Δ (seven e)).sub (lift σ)) b ∧ D P Ξ a (A.sub σ) ∧
    R P Ξ (pi L B) (sort p) ∧ R P (L :: Ξ) b B ∧ R P Ξ a V ∧ Red L V ∧
    R P Ξ (app (lam L b) a) (B.inst a) ∧ ¬ CanType P Ξ (b.inst a) ∧
    ¬ Answer P Ξ a L ∧ Block P Ξ L V ∧ ¬ Good P (A.sub σ) ∧ ¬ Safe P A ∧
    L ≠ V ∧ ¬ NF (A.sub σ) ∧ ¬ Shut A ∧ Γ ≠ [] ∧
    ∃ i, i < Γ.length ∧ ¬ (NF (σ i) ∧ NonLam (σ i))

theorem split (w : Fresh P e) (z : Tel P Z) (o : Original P e Z (seven e) H)
    (d : Direct P H) : Split P e Z H := by
  obtain ⟨_, L, _, _, _, g, t, n⟩ := d
  have bad := o.none w g t n
  obtain ⟨Γ, A, Δ, j, k, _⟩ := o
  subst H
  obtain ⟨V, _, f, y, _⟩ := Pair.appInv t
  obtain ⟨_, _, r, u, p⟩ := Repair.generation f
  obtain ⟨_, _, eq, l, _⟩ := r.pi_inv
  cases eq
  obtain ⟨_, q⟩ := domain p
  have v : R _ _ (app (lam _ _) _) _ := Has.app
    (Has.reduce rfl (Has.abs u p) (.pi l .refl)) y
  have h := fun z => bad (show CanType _ _ _ from
    by obtain ⟨_, _, a⟩ := (ResidualCall.replace u z).finish; exact ⟨_, a⟩)
  obtain ⟨σ, m, s, x, a⟩ := tailSlot g
  obtain ⟨nf, _, typed⟩ := earlier (j ▸ z : Tel P (Δ ++ A :: Γ))
  have different : L ≠ V := fun e => h ⟨_, ⟨.red l, by rw [e]; exact Fits.same.win⟩, y⟩
  have k : ¬ NF (A.sub σ) := fun b => different ((b.frozen s).trans (b.frozen (s.trans l)).symm)
  have hit := active typed nf k
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, j, ?_, rfl, m, s, x, a,
    p, u, y, l, v, bad, h, ResidualCall.cannotAgree h y (.red l), ?_, ?_, different,
    k, fun q => k (by rw [q]; exact nf), ?_, hit⟩
  · rintro rfl
    exact bad (notLast g u y l)
  · exact fun z => h ⟨_, fits (z.red (stable P) s) (Subject.sound q) (.red l), y⟩
  · exact fun z => h (z s q l y)
  · rintro rfl
    obtain ⟨_, p, _⟩ := hit
    cases p

def Located (P : Spec S) (e : S) (Z : List (Tm S)) (X V : Tm S) :=
  ∃ H, Original P e Z (seven e) H ∧ Head P H [] X V ∧
    Request P H [] X (ident (prod Z (seven e))) ∧
    Inverted P H ∧ Split P e Z H

theorem locateCrossing (w : Fresh P e) (z : Tel P Z) (x : R P Z (seven e) (sort e))
    (t : Red (old Z (seven e)) X) (v : Crossing P e (prod Z (seven e)) C X V) :
    Located P e Z X V := by
  obtain ⟨_, o, k⟩ := tracked w.base z x (sevenNF e) t v.step
  have j := ask w.base v k
  exact ⟨_, o, k, j, j.directCall.invert, split w z o j.directCall⟩

end FrontierResearch.DomainDescent
