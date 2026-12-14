import FrontierResearch.DelayedTreeTyping
import FrontierResearch.BareResult
import FrontierResearch.ChangeDomain

namespace FrontierResearch.DelayedTree
open Tm TypeChange Regular
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m n a b A B T U X Y : Tm S} {s t : S} {σ : Nat → Tm S} {K : Nat → Prop}
open BareResult HeadCall

theorem Images.identity (v : Valid P .only Γ) : Images P Γ Γ var (fun _ => True) where
  ok := v
  ordinary := by
    refine ⟨⟨fun h => Subject.sound (v.sorts h), fun l => Subject.sound (v.vars l)⟩,?_⟩
    intro i X l
    rw [sub_id]; exact Subject.sound (v.vars l)
  get l _ := ⟨_,Cover.refl _,v.vars l⟩

theorem preserve (c : Cover m n) (d : R P Γ m T) :
    ∃ U, Cover T U ∧ R P Γ n U := replace d (.identity (valid d)) c

theorem sorting (c : Cover m n) (d : R P Γ m (sort s)) : R P Γ n (sort s) :=
  sorted d (.identity (valid d)) c

/-- n can be chosen before seeing which reduct X is sorted. -/
theorem recover (c : Cover m n) (r : Red m X) (d : R P Γ X (sort s)) :
    ∃ Y, Red n Y ∧ Red X Y ∧ R P Γ Y (sort s) := by
  obtain ⟨_,p,q⟩ := c.project r
  exact ⟨_,q,Cover.reduction p,sorting p d⟩

private theorem back (d : R P Γ a X) (v : R P Γ A (sort s))
    (c : Conv A X) : D P Γ a A :=
  .conv rfl (Subject.sound d) (Subject.sound v) c.symm

private theorem shifted (c : Cover A X) (a : Tm S) :
    Fits (single a) (fun _ => True) (A.ren Nat.succ) X := by
  have f (u : Tm S) : u.ren id = u := by rw [ren_as_sub]; exact sub_id u
  have h := c.ren (τ := single a) (L := fun _ => True) (ρ := Nat.succ) (κ := id)
    (fun i => (f _).symm) (fun _ _ => trivial)
  rwa [f] at h

theorem plug (c : Cover A X) (d : R P (A :: Γ) b B) (h : R P Γ a X) :
    ∃ U, Cover (B.inst a) U ∧ R P Γ (b.inst a) U := by
  obtain ⟨_,v⟩ := ProductHead.previous d
  have e : Images P (A :: Γ) Γ (single a) (fun _ => True) := by
    refine ⟨valid h,Barrier.one (back h v (.red c.reduction)),?_⟩
    intro i T l _
    cases l with
    | zero => exact ⟨_,shifted c a,h⟩
    | succ g => exact ⟨_,shifted (.refl _) a,(valid h).vars g⟩
  obtain ⟨U,p,g⟩ := replace d e (.all _ (fun _ => trivial) b)
  exact ⟨_,p.fill,g⟩

/-- Neither a sorting of X nor a reduction X ↠ A is required. -/
theorem substitute (c : Cover A Y) (r : Red X Y)
    (d : R P (A :: Γ) b B) (h : R P Γ a X) :
    ∃ U, Cover (B.inst a) U ∧ R P Γ (b.inst a) U := plug c d (.reduce rfl h r)

theorem move (c : Cover A Y) (r : Red X Y)
    (d : R P (A :: Γ) b B) (h : R P Γ X (sort t)) :
    ∃ U, Cover B U ∧ R P (X :: Γ) b U := by
  obtain ⟨_,v⟩ := ProductHead.previous d
  have x := Subject.sound h
  have e : Images P (A :: Γ) (X :: Γ) var (fun _ => True) := by
    refine ⟨(valid h).extend h,⟨(valid x).extend x,?_⟩,?_⟩
    · intro i T l
      rw [sub_id]
      cases l with
      | zero =>
        exact .conv rfl (.start x) (.wk (Subject.sound v) x)
          (.trans (.red (r.ren _)) (.symm (.red (c.reduction.ren _))))
      | succ k => exact .wk ((valid x).vars k) x
    · intro i T l _
      cases l with
      | zero =>
        exact ⟨_,c.ren (κ := Nat.succ) (fun _ => rfl) (fun _ _ => trivial),
          .reduce rfl (.start h) (r.ren _)⟩
      | succ k => exact ⟨_,Cover.refl _,.wk ((valid h).vars k) h⟩
  exact replace d e (Cover.refl _)

/-- A normal lambda-free target supplies the required downward leg.
    This allows applied variables in the target, e.g. Πz:C.h (z e). -/
theorem bare (c : Cover A Y) (r : Bare Y) (k : Conv A X) (d : R P (A :: Γ) b B)
    (h : R P Γ a X) : ∃ U, Cover (B.inst a) U ∧ R P Γ (b.inst a) U :=
  substitute c (r.down (k.symm.trans (.red c.reduction))) d h

theorem direct (c : Cover A Y) (r : Bare Y) (d : R P Γ (app (lam A b) a) T) :
    ∃ U, Cover T U ∧ R P Γ (b.inst a) U := by
  obtain ⟨_,_,f,h,l⟩ := Pair.appInv d
  obtain ⟨_,_,p,g,_⟩ := Repair.generation f
  obtain ⟨_,_,eq,j,k⟩ := p.pi_inv
  cases eq
  obtain ⟨_,u,v⟩ := bare c r (.red j) g h
  obtain ⟨_,z,q⟩ := u.project ((k.sub (single a)).trans l)
  exact ⟨_,z,.reduce rfl v q⟩

end FrontierResearch.DelayedTree
