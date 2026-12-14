import IHeadStop

namespace FrontierResearch.IdentityHead
open Tm Regular Root Uniqueness
open Spines (Spine feed renId changeH)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
open ClosedWorld (K World Lower Upper)
open TwinStream (Head)
open WeakHead (Step)
universe u
variable {S : Type u} {P : Spec S} {e s : S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {σ : Nat → Tm S} {j : Nat}
  {X Y A B T U f d k i m n b a : Tm S} {xs : List (Tm S)}

/-- A stopping ordinary term away from sort assignments and with
    non-lambda shape has to be headed by a variable. -/
theorem neutral (d : D P Γ m T) (p : Stop m) (f : NotFn m)
    (x : ∀ s, ¬ Conv T (sort s)) :
    ∃ j xs, m = feed (var j) xs ∧ ∃ A, Lookup Γ j A := by
  induction m generalizing T with
  | var i =>
    cases view d with
    | varAt l _ => exact ⟨_, [], rfl, _, l⟩
  | sort =>
    cases view d with
    | ax _ c => exact (x _ c.symm).elim
  | pi =>
    cases view d with
    | prod _ _ _ c => exact (x _ c.symm).elim
  | lam => exact (f _ _ rfl).elim
  | app g a ih _ =>
    cases view d with
    | app y _ _ =>
      obtain ⟨j, xs, rfl, l⟩ := ih y p.left p.non (fun _ c => ClosedWorld.disjoint c.symm)
      exact ⟨j, xs ++ [a], PredicateHead.push _ _ _, l⟩

def Exposes (i : Tm S) :=
  ∃ X a xs, Settles (feed (app (app i X) a) xs)

/-- The two new variables are y and X. All older indices come
    unchanged from the context of i. -/
def Ambient (Γ : List (Tm S)) (i : Tm S) :=
  ∃ j xs, (∃ A, Lookup Γ j A) ∧ Head (generic i) (feed (var (j+2)) xs)

theorem split (r : Rules P e) (d : D P Γ i (H e)) (h : Exposes i) :
    Returns i ∨ Ambient Γ i := by
  obtain ⟨X, a, xs, t⟩ := h
  have y := t.prefix
  rw [← plug] at y
  obtain ⟨_, q, z⟩ := standard (reflect y)
  have k := Subject.reduction (genericType r d) q.red
  obtain ⟨j, ys, rfl, _, l⟩ := neutral k z (noHead k).2.1 (fun _ => varNotSort)
  by_cases w : j < 2
  · obtain ⟨rfl, rfl⟩ := onlySecond k w
    exact .inl q
  · cases l with
    | zero => omega
    | succ l =>
      cases l with
      | zero => omega
      | succ g => exact .inr ⟨_, _, ⟨_, g⟩, q⟩

theorem Ambient.fixed (a : Ambient Γ i) :
    ∃ (j : Nat) (ys : List (Tm S)), (∃ A, Lookup Γ j A) ∧ ∀ X b,
      Head (app (app i X) b) (feed (var j) (ys.map (·.sub (supply X b)))) := by
  obtain ⟨j, ys, l, p⟩ := a
  refine ⟨j, ys, l, ?_⟩
  intro X b
  have h := HeadFrame.mapHead p (supply X b)
  rw [plug, UpperCall.feedSub] at h
  exact h

theorem Ambient.impossible (a : Ambient [] i) : False := by
  obtain ⟨_, _, ⟨_, l⟩, _⟩ := a
  cases l

theorem closed (r : Rules P e) (d : D P [] i (H e)) :
    Exposes i ↔ Red i (identity e) := by
  constructor
  · intro h
    rcases split r d h with q | a
    · exact literal d q.red
    · exact a.impossible.elim
  · intro h
    exact ⟨sort e, sort e, [], _, ofIdentity h (sort e) (sort e), fun _ y => by cases y⟩

end FrontierResearch.IdentityHead
