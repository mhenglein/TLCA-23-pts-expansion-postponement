import FrontierResearch.PairWitness.Lift
import FrontierResearch.Barrier

/-!
A product Πy:A. f (λd:r.y) forces the *domain* A to expose another
product at a terminal sort. This record tracks that use only, including
an annotation which becomes r by a typed substitution.
-/
namespace FrontierResearch.PairWitness.Record
open Tm Regular HeadFrame TwinStream WeakHead Uniqueness
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {r s : S}
  {A B X Y m n f T : Tm S} {σ : Nat → Tm S}

def Skip (P : Spec S) (r : S) (Γ : List (Tm S)) (A B : Tm S) : Prop :=
  ∀ {f L}, B = app f (lam L (var 1)) →
    ∃ s, s ≠ r ∧ D P (A :: Γ) L (Tm.sort s)

private theorem notShift {L : Tm S} (x : Tm S) :
    up x ≠ lam L (var 1) := by
  intro h
  cases x with
  | lam a b =>
    have k : b.ren (under Nat.succ) = var 1 := (Tm.lam.inj h).2
    cases b with
    | var i => cases i <;> cases k
    | _ => cases k
  | _ => cases h

private theorem reflect {L : Tm S} (p : B.sub (lift σ) = app f (lam L (var 1))) :
    ∃ g M, B = app g (lam M (var 1)) ∧ L = M.sub (lift σ) := by
  cases B with
  | var i =>
    cases i with
    | zero => cases p
    | succ i =>
      change up (σ i) = _ at p
      generalize σ i = u at p
      cases u with
      | app g a => exact (notShift a (Tm.app.inj p).2).elim
      | _ => cases p
  | app g a =>
    have h : a.sub (lift σ) = lam L (var 1) := (Tm.app.inj p).2
    cases a with
    | var i =>
      cases i with
      | zero => cases h
      | succ i => exact (notShift (σ i) h).elim
    | lam M b =>
      obtain ⟨eq, t⟩ := Tm.lam.inj h
      have z : b.sub (lift (lift σ)) = var 1 := t
      cases b with
      | var j =>
        cases j with
        | zero => cases z
        | succ j =>
          cases j with
          | zero => exact ⟨_, _, rfl, eq.symm⟩
          | succ j =>
            change up (up (σ j)) = var 1 at z
            generalize σ j = u at z
            cases u <;> cases z
      | _ => cases z
    | _ => cases h
  | _ => cases p

theorem Skip.map (k : Skip P r Γ A B) (u : MapTo P .ordinary Γ Δ σ)
    (d : D P Γ A (Tm.sort s)) : Skip P r Δ (A.sub σ) (B.sub (lift σ)) := by
  intro f L p
  obtain ⟨_, _, z, rfl⟩ := reflect p
  obtain ⟨_, n, h⟩ := k z
  exact ⟨_, n, transport h (Regular.extend u (transport d u))⟩

inductive Safe (P : Spec S) (r : S) : List (Tm S) → Tm S → Prop where
  | var {Γ : List (Tm S)} {i : Nat} : Safe P r Γ (var i)
  | sort {Γ : List (Tm S)} {s : S} : Safe P r Γ (Tm.sort s)
  | app {Γ : List (Tm S)} {f a : Tm S} : Safe P r Γ f → Safe P r Γ a → Safe P r Γ (app f a)
  | lam {Γ : List (Tm S)} {A b : Tm S} {s : S} : D P Γ A (Tm.sort s) → Safe P r Γ A → Safe P r (A :: Γ) b →
      Safe P r Γ (lam A b)
  | idle {Γ : List (Tm S)} {A B : Tm S} {s : S} : D P Γ A (Tm.sort s) → Safe P r Γ A → Safe P r (A :: Γ) B →
      Skip P r Γ A B → Safe P r Γ (pi A B)
  | live {Γ : List (Tm S)} {A B : Tm S} {s : S} {X Y : Tm S} : D P Γ A (Tm.sort s) → Safe P r Γ A → Safe P r (A :: Γ) B →
      Head A (pi X Y) → Safe P r Γ (pi X Y) → Safe P r Γ (pi A B)

private def Variables (σ : Nat → Tm S) := ∀ i, ∃ j, σ i = var j

private theorem variables (h : Variables σ) : Variables (lift σ) := by
  rintro (_|i)
  · exact ⟨_, rfl⟩
  · obtain ⟨j, t⟩ := h i
    exact ⟨j+1, by rw [lift, t]; rfl⟩

private theorem Safe.rename (h : Safe P r Γ m) (u : MapTo P .ordinary Γ Δ σ)
    (v : Variables σ) : Safe P r Δ (m.sub σ) := by
  induction h generalizing Δ σ with
  | @var _ i => obtain ⟨_, t⟩ := v i; rw [sub, t]; exact .var
  | sort => exact .sort
  | app _ _ a b => exact .app (a u v) (b u v)
  | lam d _ _ a b =>
    exact .lam (transport d u) (a u v)
      (b (Regular.extend u (transport d u)) (variables v))
  | idle d _ _ k a b =>
    exact .idle (transport d u) (a u v)
      (b (Regular.extend u (transport d u)) (variables v)) (k.map u d)
  | live d _ _ p _ a b c =>
    exact .live (transport d u) (a u v)
      (b (Regular.extend u (transport d u)) (variables v)) (mapHead p σ) (c u v)

private theorem Safe.wk (h : Safe P r Γ m) (d : D P Γ A (Tm.sort s)) :
    Safe P r (A :: Γ) (up m) := by
  rw [up, ren_as_sub]
  apply h.rename _ (fun i => ⟨i+1, rfl⟩)
  refine ⟨(valid d).extend d, ?_⟩
  intro i Y k
  rw [← ren_as_sub]
  exact .wk ((valid d).vars k) d

private theorem lifted (h : ∀ i, Safe P r Δ (σ i)) (a : D P Δ A (Tm.sort s)) :
    ∀ i, Safe P r (A :: Δ) (lift σ i)
  | 0 => .var
  | i+1 => (h i).wk a

theorem Safe.subst (h : Safe P r Γ m) (u : MapTo P .ordinary Γ Δ σ)
    (v : ∀ i, Safe P r Δ (σ i)) : Safe P r Δ (m.sub σ) := by
  induction h generalizing Δ σ with
  | var => exact v _
  | sort => exact .sort
  | app _ _ a b => exact .app (a u v) (b u v)
  | lam d _ _ a b =>
    exact .lam (transport d u) (a u v)
      (b (Regular.extend u (transport d u)) (lifted v (transport d u)))
  | idle d _ _ k a b =>
    exact .idle (transport d u) (a u v)
      (b (Regular.extend u (transport d u)) (lifted v (transport d u))) (k.map u d)
  | live d _ _ p _ a b c =>
    exact .live (transport d u) (a u v)
      (b (Regular.extend u (transport d u)) (lifted v (transport d u))) (mapHead p σ) (c u v)

theorem Safe.step (h : Safe P r Γ m) (d : D P Γ m T) (p : Step m n) :
    Safe P r Γ n := by
  induction p generalizing T with
  | root =>
    cases view d with
    | app fn arg _ =>
      cases view fn with
      | abs _ prod eq =>
        obtain ⟨_, a⟩ := domain prod
        have w := Has.conv rfl arg a (piParts eq).1.symm
        cases h with
        | app l y =>
          cases l with
          | lam _ _ b =>
            apply b.subst (Barrier.one w)
            rintro (_|i)
            · exact y
            · exact .var
  | left _ ih =>
    cases view d with
    | app fn _ _ =>
      cases h with
      | app u v => exact .app (ih u fn) v

theorem Safe.head (h : Safe P r Γ m) (d : D P Γ m T) (p : Head m n) :
    Safe P r Γ n := by
  induction p with
  | nil => exact h
  | cons s _ i => exact i (h.step d s) (Subject.reduction d s.red)

end FrontierResearch.PairWitness.Record
