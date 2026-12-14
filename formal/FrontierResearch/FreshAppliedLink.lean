import FrontierResearch.FreshAppliedProject

namespace FrontierResearch.FreshApplied
open Tm Regular
open ContextStep (sh)
open HeadCall (CanType)
open SupplyReturn (Raised)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z : List (Tm S)} {e p q r t : S}
  {A B X T V f g c a d m z w : Tm S} {ρ : Nat → Nat} {i j k l : Nat} {F : Tm S → Prop}

def good (P : Spec S) (e : S) (Γ : List (Tm S)) (m : Tm S) := D P Γ m (arrow e)

theorem goodClosed (P : Spec S) (e : S) (Γ : List (Tm S)) : Closed (good P e Γ) :=
  fun y r => Subject.reduction y r

theorem arrowSorted (w : Fresh P e) (v : Valid P .only Γ) : R P Γ (arrow e) (sort e) := by
  have x := v.sorts w.ax
  exact .prod x (.wk x x) (w.rule _)

theorem rigid (w : Fresh P e) : MarkedStop.Rigid P (sort e) := MarkedStop.isolated w.isolated

theorem atArrow (w : Fresh P e) (v : CanType P Γ m) (u : good P e Γ m) :
    R P Γ m (arrow e) := by
  obtain ⟨_, k⟩ := v
  exact .reduce rfl k (MarkedStop.rigidPi .sort (rigid w) u (Subject.sound k))

theorem constantTyped (w : Fresh P e) (x : R P Γ m (arrow e)) :
    R P Γ (constant e m) (arrow e) := by
  have h := (valid x).sorts w.ax
  have y : R P Γ (app m (sort e)) (sort e) := .app (B := sort e) x h
  exact .abs (.wk y h) (arrowSorted w (valid x))

/-- Z is the context before the local changes. The protected terms
    come from a common prefix, so their R typability can be moved. -/
structure Link (P : Spec S) (e : S) (Γ Z Δ : List (Tm S)) (ρ : Nat → Nat) (F : Tm S → Prop) : Prop where
  fresh : Fresh P e
  old : MapTo P .only Γ Z (fun j => var (ρ j))
  valid : Valid P .only Δ
  closed : Closed F
  typed : ∀ {a}, F a → good P e Δ a
  keep : ∀ {a}, F a → CanType P Z a → CanType P Δ a
  vars : ∀ {i T}, Lookup Γ i T → ∃ V, Trim e F (T.ren ρ) V ∧ R P Δ (var (ρ i)) V

theorem Link.before (l : Link P e Γ Z Δ ρ F) (t : R P Γ m T) : R P Z (m.ren ρ) (T.ren ρ) := by
  rw [ren_as_sub, ren_as_sub]
  exact transport t l.old

theorem Link.up (l : Link P e Γ Z Δ ρ F) (y : R P Γ A (sort p)) (x : R P Δ X (sort q))
    (h : Trim e F (A.ren ρ) X) : Link P e (A :: Γ) (A.ren ρ :: Z) (X :: Δ) (under ρ) (Raised F) where
  fresh := l.fresh
  old := by
    have k := l.before y
    have e : (fun j => var (S := S) (under ρ j)) = lift (fun j => var (ρ j)) := by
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

theorem Link.drop (l : Link P e (A :: Γ) Z Δ ρ F) : Link P e Γ Z Δ (fun i => ρ (i+1)) F where
  fresh := l.fresh
  old := Regular.tail l.old
  valid := l.valid
  closed := l.closed
  typed := l.typed
  keep := l.keep
  vars c := by
    obtain ⟨_, e, g⟩ := l.vars (.succ c)
    rw [ren_ren] at e
    exact ⟨_, e, g⟩

theorem Link.same (f : Fresh P e) (v : Valid P .only Γ) : Link P e Γ Γ Γ id (good P e Γ) where
  fresh := f
  old := ⟨v, fun k => by change R P Γ _ (sub var _); rw [sub_id]; exact v.vars k⟩
  valid := v
  closed := goodClosed _ _ _
  typed := fun h => h
  keep := fun _ h => h
  vars g := by rw [Spines.renId]; exact ⟨_, .same _, v.vars g⟩

theorem Link.wrap (l : Link P e Γ Z Δ ρ F) (w : F (m.ren ρ)) (k : R P Γ m T) :
    R P Δ (constant e (m.ren ρ)) (arrow e) :=
  constantTyped l.fresh (atArrow l.fresh (l.keep w ⟨_, l.before k⟩) (l.typed w))

end FrontierResearch.FreshApplied
