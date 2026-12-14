import FrontierResearch.PredicateBinderHead

namespace FrontierResearch.PredicateBinder
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules Tel dummy wrap anywhere dummySort)
open SingleChange (SomeSort)
open HeadCall (CanType Recover)
open TwinStream (Head)
open FixedPredicate (Track still)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e s t : S} {B L I f g b a d z : Tm S}
  {j k l : Nat} {p₀ r y h u w : Tm S}

structure PairData (P : Spec S) (e : S) (p₀ I L : Tm S) : Prop where
  typed : R P [] p₀ (testTy e)
  initial : Red (app p₀ (before e)) (dummy e I)
  sorted : ∃ s, R P [] I (sort s)
  exposes : Head (app p₀ (after e)) (dummy e L)

def call (e : S) (f p₀ : Tm S) := app (app f p₀) (sort e)
def sample (e : S) (f p₀ : Tm S) := wrap e (call e f p₀)

theorem bind (x : R P Γ f (declares e g)) (u : R P [] p₀ (testTy e)) :
    R P Γ (app f p₀) (app p₀ g) := by
  have d := Has.app x (anywhere u (valid x))
  rwa [inst, sub, sh, unshift] at d

theorem ending (r : Rules P e) (x : R P Γ f (declares e g))
    (u : R P [] p₀ (testTy e)) (k : Red (app p₀ g) (dummy e I)) (s : R P [] I (sort t)) :
    R P Γ (sample e f p₀) (dummy e I) := by
  have b := (valid x).sorts r.ax
  have d := Has.app (Has.reduce rfl (bind x u) k) b
  rw [inst_ren_succ] at d
  exact .abs (.wk d b) (anywhere (dummySort r s) (valid x))

theorem PairData.track (v : PairData P e p₀ I L) (z : Track P Γ f (new e)) (w : still f) :
    Track P Γ (call e f p₀) L := by
  have d : Track P Γ _ _ := z.neutral .nil w p₀
  rw [inst, sub, sh, unshift] at d
  have h : Track P Γ _ _ := d.neutral v.exposes (w.app _) (sort e)
  rwa [inst_ren_succ] at h

theorem PairData.read (r : Rules P e) (v : PairData P e p₀ I L) (z : Track P Γ f (new e))
    (w : still f) (a : Recover P Γ (sample e f p₀)) : SomeSort P [] L := by
  obtain ⟨_, _, _, l, x, y⟩ := ContextForce.sortedBody r.ax a
  have j := v.track z w l x
  have b : R P [] (app p₀ (after e)) (sort e) := .app (B := sort e) v.typed (both r).2
  exact SingleChange.stripDummy Tel.nil.valid (SingleChange.dropOlder (Γ := []) (Δ := Γ)
    r b v.exposes.red ⟨_, _, .pi .refl (j.ren _), dummySort r y⟩)

theorem PairData.back (r : Rules P e) (v : PairData P e p₀ I L) (x : R P Γ f (new e))
    (a : SomeSort P [] L) : CanType P Γ (sample e f p₀) := by
  obtain ⟨_, _, l, y⟩ := a
  exact ⟨_, ending r x v.typed (v.exposes.red.trans (.pi .refl (l.ren _))) y⟩

end FrontierResearch.PredicateBinder
