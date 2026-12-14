import FrontierResearch.PolyReturnConsume

namespace FrontierResearch.PolyReturn
open Tm Regular
open ExtraArgument.Fixed (NF)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p q t : S}
  {A B X U V W M f g c a d z : Tm S} {σ : Nat → Tm S} {i j l : Nat} {path : List Bool}

theorem atResult (v : Scheme P e X) (c : Conv (pi A B) (X.sub σ))
    (l : Watches P e Γ (pi A B) X σ)
    (g : R P Γ f (X.sub σ)) (h : R P Γ a V) (p : Conv A V) :
    ∃ W, Trace P e Γ (B.inst a) W ∧ R P Γ (app f a) W := by
  cases v with
  | @param i =>
    have u := (l (i := i) (path := []) (by simp [address])).last
    rw [sub, ← u] at g
    exact ⟨_, .same, NormalTelescope.applyConv g h p.symm⟩
  | base =>
    obtain ⟨_, j, t⟩ := c.join
    obtain ⟨_, _, eq, _⟩ := j.pi_inv
    rw [t.fromSort] at eq
    cases eq
  | all v =>
    obtain ⟨u, z⟩ := Uniqueness.piParts c
    have y := Has.reduce rfl h (NF.sort.down (p.symm.trans u))
    have r := Has.app g y
    have q := convSub z (single a)
    rw [← inst, ← inst, pushSub] at q
    rw [pushSub] at r
    exact ⟨_, .result v q (l.all z (Subject.sound y)), r⟩
  | arrow v _ =>
    rw [NormalTelescope.arrSub] at c g
    obtain ⟨u, z⟩ := Uniqueness.piParts c
    have r := NormalTelescope.applyConv g h (p.symm.trans u)
    have q := convSub z (single a)
    rw [← inst, ← inst, inst_ren_succ] at q
    rw [inst_ren_succ] at r
    exact ⟨_, .result v q (l.arrow a), r⟩

theorem Trace.apply (g : R P Γ f U) (h : R P Γ a V)
    (u : Trace P e Γ (pi A B) U) (t : Trace P e Γ A V) :
    ∃ W, Trace P e Γ (B.inst a) W ∧ R P Γ (app f a) W := by
  generalize eq : pi A B = M at u
  cases u with
  | same =>
    cases eq
    exact ⟨_, .same, NormalTelescope.applyConv g h t.conv.symm⟩
  | result v c y =>
    rw [← eq] at c y
    exact atResult v c y g h t.conv
  | cod d z =>
    cases eq
    have j := Has.conv rfl (Subject.sound h) d t.conv.symm
    exact ⟨_, z.move (Barrier.one j), NormalTelescope.applyConv g h t.conv.symm⟩

end FrontierResearch.PolyReturn
