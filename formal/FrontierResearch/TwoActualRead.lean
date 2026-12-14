import FrontierResearch.TwoActualSix

namespace FrontierResearch.TwoActual
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Tel prod closedRen anywhere)
open SingleChange (tag SomeSort)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e p q s t : S}
  {A T U V I E f g b c a d m z w : Tm S} {σ τ : Nat → Tm S} {ρ : Nat → Nat} {j k l lo : Nat}

/-- Either possible spine can still take the original instance as
    its assignment, even if no sorting for that instance is known. -/
theorem Input.use (v : Input P e Z E σ) (k : Red (call Z E σ) m) :
    R P [prod Z E] m (E.sub σ) := by
  have d := ActualIdentity.supplyLonger v.args (Tel.nil.valid.extend v.y)
  have a := Has.start v.y
  rw [closedRen v.y] at a
  rcases ActualIdentity.two v.args (v.tel.normalProd v.normal) k with rfl | rfl
  · have b := Has.app (anywhere v.id (valid a)) a
    rw [inst_ren_succ] at b
    exact d.use v.y b
  · exact d.use v.y a

theorem Input.readReturn (v : Input P e Z E σ) (j : Red (call Z E σ) m)
    (x : SomeSort P [] (box e lo (prod Z E) I m)) : SomeSort P [] (E.sub σ) := by
  obtain ⟨_, _, k, y⟩ := x
  obtain ⟨_, _, rfl, a, _⟩ := k.pi_inv
  obtain ⟨_, b⟩ := Regular.domain y
  have u := SingleChange.unpackClosed (Tel.nil.valid.extend v.y)
    (T := tag e I (call Z E σ)) ⟨_, _, .trans (.pi .refl
      (.pi .refl (.app .refl ((Red.lam .refl (j.ren Nat.succ)).ren _)))) a, b⟩
  exact ActualIdentity.recoverSupply v.rules v.tel v.typed v.normal v.args
    (ActualIdentity.exposeTag (Tel.nil.valid.extend v.y) u)

theorem stripClosed (x : R P [] T U) (l : Red T V) (h : R P [A] V (sort p)) :
    R P [] V (sort p) := by
  have k : Red (sh T) V := by rw [sh, closedRen x]; exact l
  have u := Thin.drop Tel.nil.valid h k
  have s : V.ren Nat.pred = V := by
    exact (Thin.through (ρ := Nat.pred) (τ := id) l
      (by rw [closedRen x, Spines.renId])).trans (Spines.renId _)
  rw [s] at u
  exact u

theorem Input.readType (v : Input P e Z E σ) (k : Red (stage e Z E σ) I)
    (t : R P [] (box e lo (prod Z E) I m) (sort p)) : ∃ q, R P [] I (sort q) := by
  obtain ⟨_, d⟩ := Regular.domain t
  obtain ⟨_, z⟩ := codomain d
  obtain ⟨_, x⟩ := Regular.domain z
  obtain ⟨_, y⟩ := Regular.domain x
  obtain ⟨_, g⟩ := codomain y
  have u := Thin.drop (Tel.nil.valid.extend v.y) g (m := I) .refl
  rw [Thin.lower] at u
  exact ⟨_, stripClosed v.initial k u⟩

theorem Input.readLater (v : Input P e Z E σ) (k : Red (stage e Z E σ) I)
    (t : SomeSort P [] (box e lo (prod Z E) I m)) : SomeSort P [] I := by
  obtain ⟨_, _, l, d⟩ := t
  obtain ⟨_, _, rfl, a, _⟩ := l.pi_inv
  obtain ⟨_, b⟩ := Regular.domain d
  obtain ⟨_, _, rfl, y, c⟩ := a.pi_inv
  cases (v.tel.normalProd v.normal).frozen y
  obtain ⟨_, z⟩ := codomain b
  obtain ⟨_, _, rfl, f, _⟩ := c.pi_inv
  obtain ⟨_, x⟩ := Regular.domain z
  obtain ⟨_, _, rfl, g, _⟩ := f.pi_inv
  obtain ⟨_, w⟩ := Regular.domain x
  obtain ⟨_, _, j, u⟩ := SingleChange.stripDummy (Tel.nil.valid.extend v.y)
    (e := e) (U := I) ⟨_, _, g, w⟩
  exact ⟨_, _, j, stripClosed v.initial (k.trans j) u⟩

end FrontierResearch.TwoActual
