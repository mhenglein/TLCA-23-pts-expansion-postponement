import FrontierResearch.PredicateHeadDuplicate

namespace FrontierResearch.PredicateHead
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules Tel dummy closedRen anywhere)
open HeadCall (Recover)
open Uniqueness (view)
open PredicateBinder (testTy base predicate family)
open ActualIdentity (ident Crossing)
open FixedPredicate (two)
universe u
variable {S : Type u} {P : Spec S} {e p q t : S} {A C X Y V W F : Tm S}
  {u v a b c d f h r w x z : Tm S} {j k l : Nat}

theorem atFunction (h : Recover P [] (predicate e X F a)) :
    Recover P [base e] F := by
  obtain ⟨_, k, _, v⟩ := h
  obtain ⟨_, _, _, rfl, _, l, _⟩ := stays k
  obtain ⟨_, _, _, b, _⟩ := Repair.generation v
  obtain ⟨_, _, z, _, _⟩ := Pair.appInv b
  obtain ⟨_, _, _, f, _⟩ := Pair.appInv z
  exact ⟨_, l, _, f⟩

theorem lostFamily (h : Crossing P e Y C X V) : ¬ Recover P [] (family e V C) := by
  obtain ⟨_, r⟩ := h.rest
  rintro ⟨_, t, _, v⟩
  obtain ⟨_, _, rfl, l, k⟩ := Root.fromLam (A := V) (b := dummy e C) t
  obtain ⟨_, _, _, d, _⟩ := Repair.generation v
  obtain ⟨_, _, rfl, _, _⟩ := k.pi_inv
  cases view (Subject.sound d) with
  | prod _ _ _ c =>
    obtain ⟨_, j, q⟩ := c.join
    rw [j.fromSort] at q
    obtain ⟨_, _, u, a⟩ := SingleChange.stripDummy (valid d) ⟨_, _, k, .reduce rfl d q⟩
    exact h.under u _ (SingleChange.returnUp r.first l a)

/-- The same forced contraction in two copies of X. The supplied type
    may advance through the whole route. The annotation cannot. -/
theorem good (r : Rules P e) (h : Crossing P e Y C X V) (x : Red X W) :
    R P [] (predicate e W (family e X C) (ident Y)) (testTy e) := by
  obtain ⟨_, k⟩ := h.rest
  have v := h.step.one.red.trans k.red
  have w := (ActualIdentity.Route.step (F := fun a => R P [] a (sort e)) h.first h.step k).all x
  have t := PredicateBinder.familyTy r h.first h.body
  exact PredicateBinder.form r w (.reduce rfl t (.pi x .refl))
    (anywhere (ActualIdentity.identity r h.domain) (Tel.nil.valid.extend (PredicateBinder.baseSort r)))
    ((Conv.red v).symm.trans (Conv.red x))

theorem bad (h : Crossing P e Y C X V) (W a : Tm S) :
    ¬ Recover P [] (predicate e W (sh (family e V C)) a) :=
  fun p => lostFamily h (ContextForce.drop Tel.nil.valid (atFunction p))

theorem cut (r : Rules P e) (h : Crossing P e Y C X V) (W a : Tm S) :
    Erasing.One (predicate e W (family e X C) a) (predicate e W (sh (family e V C)) a) ∧
    Par (predicate e W (family e X C) a) (predicate e W (sh (family e V C)) a) := by
  rw [← closedRen (PredicateBinder.familyTy r h.first h.body) Nat.succ]
  have k := h.step.ren Nat.succ
  exact ⟨.body (.funPos (.arg (.ann k.one))),
    .lam (.id _) (.app (.app (.id _) (.lam k.parallel (.id _))) (.id _))⟩

end FrontierResearch.PredicateHead
