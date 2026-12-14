import FrontierResearch.AppliedHoleProject

namespace FrontierResearch.AppliedHole
open Tm Regular
open Uniqueness (unique)
open ContextStep (sh)
open HeadCall (CanType)
open Loop (Term s)
open Delay (P)
open SupplyReturn (Raised)
variable {Γ Δ Z : List Term} {A B X T V g c a d m t r u v : Term} {ρ : Nat → Nat}
  {i j k l : Nat} {F : Term → Prop}

variable {o : Term}

def good (Γ : List Term) (m : Term) := D P Γ m arrow

theorem goodClosed (Γ : List Term) : Closed (good Γ) := fun y r => Subject.reduction y r

theorem sorted (d : D P Γ m T) : D P Γ T s := by
  rcases regular d with ⟨_, rfl⟩ | ⟨_, k⟩
  · exact (valid d).sorts trivial
  exact k

theorem arrowSorted (v : Valid P .only Γ) : R P Γ arrow s := by
  have x : R P Γ s s := v.sorts trivial
  exact .prod x (.wk x x) trivial

theorem atArrow (w : CanType P Γ m) (u : good Γ m) : R P Γ m arrow := by
  obtain ⟨_, k⟩ := w
  exact .reduce rfl k ((ExtraArgument.Fixed.NF.pi .sort .sort).down
    (unique Reflection.oneSort.1 (Subject.sound k) u))

theorem constantTyped (r : R P Γ o s) (x : R P Γ m arrow) : R P Γ (constant o m) arrow := by
  have h : R P Γ s s := (valid x).sorts trivial
  have y : R P Γ (app m o) s := .app (B := s) x r
  exact .abs (.wk y h) (arrowSorted (valid x))

/-- Z is the context before the local changes. The protected terms
    come from a common prefix, so their R typability can be moved. -/
structure Link (Γ Z Δ : List Term) (ρ : Nat → Nat) (F : Term → Prop) (o : Term) : Prop where
  terminal : SortWitness.NoPi o
  point : R P Δ o s
  old : MapTo P .only Γ Z (fun j => var (ρ j))
  valid : Valid P .only Δ
  closed : Closed F
  typed : ∀ {a}, F a → good Δ a
  keep : ∀ {a}, F a → CanType P Z a → CanType P Δ a
  vars : ∀ {i T}, Lookup Γ i T → ∃ V, Trim F o (T.ren ρ) V ∧ R P Δ (var (ρ i)) V

theorem Link.before (l : Link Γ Z Δ ρ F o) (t : R P Γ m T) : R P Z (m.ren ρ) (T.ren ρ) := by
  rw [ren_as_sub, ren_as_sub]
  exact transport t l.old

theorem Link.up (l : Link Γ Z Δ ρ F o) (y : R P Γ A s) (x : R P Δ X s)
    (h : Trim F o (A.ren ρ) X) : Link (A :: Γ) (A.ren ρ :: Z) (X :: Δ) (under ρ) (Raised F) (sh o) where
  terminal := DependentDomain.upNP l.terminal
  point := .wk l.point x
  old := by
    have k := l.before y
    have e : (fun j => var (S := Unit) (under ρ j)) = lift (fun j => var (ρ j)) := by
      funext i
      cases i <;> rfl
    rw [e, ren_as_sub]
    rw [ren_as_sub] at k
    exact extend l.old k
  valid := l.valid.extend x
  closed := Closed.up l.closed
  typed := by
    rintro _ ⟨_, k, rfl⟩
    exact .wk (l.typed k) (Subject.sound x)
  keep := by
    rintro _ ⟨a, k, rfl⟩ ⟨_, d⟩
    have z := Thin.drop l.old.valid d (m := a) .refl
    rw [Thin.lower] at z
    obtain ⟨_, t⟩ := l.keep k ⟨_, z⟩
    exact ⟨_, .wk t x⟩
  vars c := by
    cases c with
    | zero =>
      have k := h.up
      unfold sh at k
      rw [ren_ren] at k ⊢
      exact ⟨_, k, .start x⟩
    | succ t =>
      obtain ⟨_, e, g⟩ := l.vars t
      have k := e.up
      unfold sh at k
      rw [ren_ren] at k ⊢
      exact ⟨_, k, .wk g x⟩

theorem Link.drop (l : Link (A :: Γ) Z Δ ρ F o) : Link Γ Z Δ (fun i => ρ (i+1)) F o where
  terminal := l.terminal
  point := l.point
  old := Regular.tail l.old
  valid := l.valid
  closed := l.closed
  typed := l.typed
  keep := l.keep
  vars c := by
    obtain ⟨_, e, g⟩ := l.vars (.succ c)
    rw [ren_ren] at e
    exact ⟨_, e, g⟩

theorem Link.same (v : Valid P .only Γ) (r : R P Γ o s) (t : SortWitness.NoPi o) :
    Link Γ Γ Γ id (good Γ) o where
  terminal := t
  point := r
  old := ⟨v, fun k => by change R P Γ _ (sub var _); rw [sub_id]; exact v.vars k⟩
  valid := v
  closed := goodClosed _
  typed := fun h => h
  keep := fun _ h => h
  vars g := by rw [Spines.renId]; exact ⟨_, .same _, v.vars g⟩

theorem Link.wrap (l : Link Γ Z Δ ρ F o) (w : F (m.ren ρ)) (k : R P Γ m T) :
    R P Δ (constant o (m.ren ρ)) arrow :=
  constantTyped l.point (atArrow (l.keep w ⟨_, l.before k⟩) (l.typed w))

end FrontierResearch.AppliedHole
