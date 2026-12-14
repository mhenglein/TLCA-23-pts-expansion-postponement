import FrontierResearch.PredicateBinderIdentity

namespace FrontierResearch.PredicateBinder
open Tm Regular
open NormalTelescope (Rules Tel dummy closed anywhere dummySort)
open ClosedReturn (Lost)
open TwinStream (Head)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e t : S}
  {A C L Y I F f g b c a d : Tm S} {k lo : Nat} {p₀ r y h : Tm S}

def family (e : S) (A C : Tm S) := lam A (dummy e C)

theorem familyTy (r : Rules P e) (x : R P Γ A (sort e)) (d : R P (A :: Γ) C (sort t)) :
    R P Γ (family e A C) (predTy A e) :=
  .abs (dummySort r d) (FixedPredicate.predForm r x)

def predicate (e : S) (A F a : Tm S) := lam (base e) (applyTo (var 0) A F a)

theorem form (r : Rules P e) (x : R P [] A (sort e)) (y : R P [] F (predTy A e))
    (a₀ : R P [base e] a Y) (k : Conv Y A) :
    R P [] (predicate e A F a) (testTy e) := by
  have b := baseSort r
  have g := Tel.nil.valid.extend b
  exact abstract e _ (use (g.vars (SingleChange.firstVar b [])) (anywhere x g)
    (anywhere y g) a₀ k) r

theorem expose (x : R P [] A (sort e)) (y : R P [] F (predTy A e)) (g a : Tm S) :
    Head (app (predicate e A F a) g) (applyTo g A F (a.inst g)) := by
  refine .cons .root ?_
  rw [inst, applySub, closed x, closed y]
  exact .nil

theorem direct (r : Rules P e) (x : R P [] A (sort e)) (c : R P [A] C (sort t))
    (y : R P [] a Y) (k : Conv Y A) :
    PairData P e (predicate e A (family e A C) a) (C.inst (delay A a)) (C.inst a) := by
  have f := familyTy r x c
  have h (g : Tm S) := expose x f g a
  simp only [inst, closed y] at h
  exact ⟨form r x f (anywhere y (Tel.nil.valid.extend (baseSort r))) k,
    ((h _).trans ((deferred _ _ _ _).trans (headDummy _ _ _ _))).red,
    ⟨_, instantiate c (FixedPredicate.delayId r x y k)⟩,
    (h _).trans ((immediate _ _ _ _).trans (headDummy _ _ _ _))⟩

def Failure (P : Spec S) (e : S) (Q : Tm S → Prop) :=
  ∃ p₀ I L, PairData P e p₀ I L ∧ Q p₀ ∧ Lost P [] L

theorem fullFailure (r : Rules P e) (a : ActualIdentity.Exact P e lo) :
    Failure P e (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, d, _⟩ := a
  obtain ⟨_, h⟩ := d.rest
  have k := d.step.one.red.trans h.red
  exact ⟨_, _, _, direct r d.first d.body (ActualIdentity.identity r d.domain)
    (Conv.red k).symm, trivial, d.plugged⟩

end FrontierResearch.PredicateBinder
