import FrozenPack

namespace FrontierResearch.Frozen
open Tm Regular
open NormalTelescope (applyConv)
open Uniqueness (piParts)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {G Γ Δ Z : List (Tm S)} {s t : S} {A B X Y T U V W F : Tm S}
  {u v a b c f g h n r x y z m : Tm S} {σ τ : Nat → Tm S} {i j l : Nat}
open Uniqueness (view)
open ResidualCall (Source Site call reflMap)
variable {H : Source S} {d M N : Tm S} {ρ : Nat → Nat} {p q o : S}

open ReturnSite (input lhs rhs argument first second actual place)
open FreshApplied (Fresh)
variable {e : S} {L : Tm S}
open NormalTelescope (Rules dummy dummySort)
open ReturnSite (slot useId guardAt readAt)

/-- The package has exactly one redex and the actual variable
    has exactly one assignment. The chosen source is therefore fixed. -/
theorem packUnique (h : Site H (source e) m) : H = ReturnSite.mark e ∧ m = target e := by
  change Site H (pi (sort e) (pi (var 0) (lhs e))) m at h
  cases h with
  | dom u => cases u
  | cod t =>
    cases t with
    | dom u => cases u
    | cod k =>
      obtain ⟨rfl, rfl⟩ := ReturnSite.unique k
      exact ⟨rfl, rfl⟩

theorem packTerminal (h : Site H (target e) m) : False := by
  change Site H (pi (sort e) (pi (var 0) (rhs e))) m at h
  cases h with
  | dom u => cases u
  | cod t =>
    cases t with
    | dom u => cases u
    | cod k => exact ReturnSite.terminal k

theorem alone (h : R P (target e :: Γ) (var 0) T) : T = target e := by
  have l : Red (target e) T := Pair.varInv h .zero
  apply Erasing.iterate (G := fun m => m = target e) _ l rfl
  rintro _ _ t rfl
  obtain ⟨_, j⟩ := DomainDescent.locate t
  exact (packTerminal j).elim

theorem onlyFirst (d : Red (source e) A) (k : Site H A B) :
    H = ReturnSite.mark e ∧ A = source e ∧ B = target e := by
  have g : A = source e ∨ A = target e := by
    apply Erasing.iterate (G := fun m => m = source e ∨ m = target e) _ d (.inl rfl)
    rintro _ _ t (rfl | rfl)
    · obtain ⟨_, j⟩ := DomainDescent.locate t
      exact .inr (packUnique j).2
    · obtain ⟨_, j⟩ := DomainDescent.locate t
      exact (packTerminal j).elim
  rcases g with rfl | rfl
  · obtain ⟨u, v⟩ := packUnique k
    exact ⟨u, rfl, v⟩
  · exact (packTerminal k).elim

def initialCall (e : S) (L z : Tm S) : Source S :=
  ⟨[], source e, bodyAt e L z, var 0⟩

/-- With a genuinely failed contractum the fixed Link into the
    identity position does not require any choice of substitution. -/
theorem enter (r : Rules P e) (l : R P Γ L (sort e)) (d : Red L U)
    (x : R P Γ z U)
    (bad : ¬ HeadCall.CanType P (target e :: Γ) ((bodyAt e L z).inst (var 0))) :
    Link P (target e :: Γ) (initialCall e L z) (ReturnSite.mark e) := by
  obtain ⟨T, t⟩ := before r l d x
  have f := packed r (valid l) (second r)
  have y := packed r ((valid l).extend f) (first r)
  have a : R P (target e :: Γ) (var 0) (target e) := .start f
  obtain ⟨_, _, g, _, _⟩ := Pair.appInv t
  obtain ⟨_, _, _, b, _⟩ := Repair.generation g
  have k := refute b bad
  have q : Block P (target e :: Γ) [] (source e) (target e) :=
    Classical.byContradiction fun o => k ⟨_, ⟨.red (packedSite e).event.one.red, o⟩, a⟩
  have eq : (ReturnSite.mark e).over [] = ReturnSite.mark e := by
    simp [Source.over]
  refine ⟨[], _, _, _, _, _, _, _, _, _, .start (valid (Subject.sound t)), t, ?_,
    y, a, k, .refl, packedSite e, .refl, k, ⟨_, .same, a⟩, q, eq.symm⟩
  intro j
  obtain ⟨_, _, k⟩ := j.finish
  exact bad ⟨_, k⟩

end FrontierResearch.Frozen
