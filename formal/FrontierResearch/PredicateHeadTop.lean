import FrontierResearch.PredicateHeadArity

namespace FrontierResearch.PredicateHead
open Tm Regular
open NormalTelescope (Rules Tel)
open SingleChange (SomeSort)
open Uniqueness (view piParts)
open TwinStream (Head)
open PredicateBinder (PairData before after delay applyTo base predicate)
open ClosedReturn (Lost)
universe u
variable {S : Type u} {P : Spec S} {e p q t : S} {A B L X Y T I F : Tm S}
  {p₀ v a b c d f g h m r w y z : Tm S} {args : List (Tm S)} {σ : Nat → Tm S} {j k l : Nat}

structure Top (e : S) (p₀ X F a : Tm S) : Prop where
  red : Red p₀ (predicate e X F a)
  passes : ∀ g, Head (app p₀ g) (applyTo g (X.inst g) (F.inst g) (a.inst g))

theorem Top.imm (h : Top e p₀ X F a) :
    Head (app p₀ (after e)) (app (F.inst (after e)) (a.inst (after e))) :=
  (h.passes _).trans (PredicateBinder.immediate _ _ _ _)

theorem Top.defers (h : Top e p₀ X F a) :
    Head (app p₀ (before e))
      (app (F.inst (before e)) (delay (X.inst (before e)) (a.inst (before e)))) :=
  (h.passes _).trans (PredicateBinder.deferred _ _ _ _)

theorem sortResult (v : PairData P e p₀ I L) (h : Red (app p₀ (after e)) (pi A B))
    (d : R P [] (pi A B) T) : SomeSort P [] L :=
  by
    cases view (Subject.sound d) with
    | prod _ _ _ c =>
      obtain ⟨_, j, k⟩ := c.join
      rw [j.fromSort] at k
      exact SingleChange.stripDummy Tel.nil.valid ⟨_, _, v.exposes.factor h, .reduce rfl d k⟩

theorem outer (r : Rules P e) (v : PairData P e p₀ I L) (d : SoundBelow P [] p₀)
    (h : Red p₀ (lam (base e) (pi A B))) : SomeSort P [] L := by
  obtain ⟨_, k, _, y⟩ := d h
  obtain ⟨_, _, rfl, w, q⟩ := Root.fromLam k
  cases (PredicateBinder.normal e).1.frozen w
  obtain ⟨_, _, rfl, _, _⟩ := q.pi_inv
  obtain ⟨_, _, _, z, _⟩ := Repair.generation y
  exact sortResult v ((Red.app (h.trans k) .refl).trans .beta)
    (instantiate z (PredicateBinder.both r).2)

theorem first (r : Rules P e) (v : PairData P e p₀ I L) (d : SoundBelow P [] p₀)
    (lost : Lost P [] L) : ∃ X F a, Top e p₀ X F a := by
  obtain ⟨A, b, h, k⟩ := PredicateUse.inspect v.exposes
  have j : Red A (base e) := by
    cases view (Subject.reduction (Subject.sound v.typed) h.red) with
    | abs _ _ c =>
      obtain ⟨_, l, m⟩ := (piParts (X := base e) (Y := sort e) c).1.join
      cases (PredicateBinder.normal e).1.frozen m
      exact l
  have f := h.red.trans (.lam j .refl)
  rcases splitPi (σ := single (after e)) k with ⟨_, _, y⟩ | g
  · exact (TwoActual.noSort.mp lost (outer r v d (f.trans (.lam .refl y.red)))).elim
  obtain ⟨args, y⟩ := unique g
  have p := f.trans (.lam .refl y.red)
  cases view (Subject.reduction (Subject.sound v.typed) p) with
  | abs t _ c =>
    obtain ⟨X, F, a, rfl⟩ := arity t (piParts (X := base e) (Y := sort e) c).2
    exact ⟨X, F, a, p, fun w => (h.left w).trans (.cons .root
      (HeadFrame.mapHead y (single w)))⟩

end FrontierResearch.PredicateHead
