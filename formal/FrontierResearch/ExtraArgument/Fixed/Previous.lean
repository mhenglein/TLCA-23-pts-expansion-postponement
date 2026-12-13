import FrontierResearch.ExtraArgument.Fixed.Obstruction

namespace FrontierResearch.ExtraArgument.Fixed
open Tm Regular Uniqueness
open PairWitness (tag up)
open HeadCall (CanType)
open TwinStream (Head)

variable {Γ : List T} {U V X Y : T} {p : S}

private theorem agree (a : D Θ Γ N X) (b : D Θ Γ N Y) : Conv X Y := by
  cases view a with
  | abs h _ c =>
    cases view b with
    | abs g _ k =>
      cases view h with
      | varAt l d =>
        cases view g with
        | varAt j y =>
          cases lookupEq l j
          exact c.symm.trans ((piCod _ (d.symm.trans y)).trans k)

private theorem tagType (v : Valid Θ .only Γ) (d : D Θ Γ (tag r) E)
    (h : CanType Θ Γ N) : R Θ Γ (tag r) E := by
  obtain ⟨_, t⟩ := h
  cases view d with
  | app f a c =>
    have b := agree a (Subject.sound t)
    cases view f with
    | varAt l u =>
      obtain ⟨_, k, j⟩ := u.join
      obtain ⟨_, _, rfl, m, n⟩ := j.pi_inv
      obtain ⟨_, z, w⟩ := ((Conv.red m).symm.trans b).join
      have fn := Has.reduce rfl (v.vars l) (k.trans (.pi z .refl))
      have b' := Has.app fn (.reduce rfl t w)
      have l' := (Conv.red (n.sub (single N))).symm.trans c
      exact .reduce rfl b' (NF.sort.down l')

private theorem tagOrdinary (u : R Θ Γ V E) (l : Red V seven) : D Θ Γ (tag r) E := by
  have d := qBox (Subject.reduction (Subject.sound u) l)
  cases view d with
  | prod _ b w c =>
    cases sortEq c
    cases (inputs w).2
    have g := instantiate b ((valid d).sorts gate.base)
    change D Θ _ (((tag r).ren Nat.succ).inst E) _ at g
    rw [inst_ren_succ] at g
    exact g

/-- Weak-head exposure is needed for the forward implication. A full
    reduction suffices to lift a positive answer from the older context. -/
theorem liftAnswer (u : R Θ (U :: Γ) V E) (l : Red V seven) (a : Answer Γ U) :
    Answer (U :: Γ) V := by
  have t := tagType (valid u) (tagOrdinary u l) a
  have s := (valid u).sorts gate.base
  exact (Early.demand gate u).mpr ⟨_,l,.prod s (.wk t s) gate.other⟩

theorem previous (u : R Θ (U :: Γ) V E) (h : Head V seven) :
    Ordinary Γ U ∧ (Answer (U :: Γ) V ↔ Answer Γ U) := by
  have v := tagOrdinary u h.red
  constructor
  · cases view v with | app _ a _ => exact ⟨_,a⟩
  refine ⟨?_,liftAnswer u h.red⟩
  intro t
  obtain ⟨_,l,x⟩ := (Early.demand gate u).mp t
  obtain ⟨_,_,rfl⟩ := isProduct (Subject.sound x)
  rw [normal (h.factor l)] at x
  obtain ⟨_,y⟩ := codomain x
  have z := Thin.drop (valid u) y (Red.refl (t := up (tag r)))
  change R Θ _ (((tag r).ren Nat.succ).ren Nat.pred) _ at z
  rw [Thin.lower] at z
  obtain ⟨_,_,_,a,_⟩ := Pair.appInv z
  exact ⟨_,a⟩

end FrontierResearch.ExtraArgument.Fixed
