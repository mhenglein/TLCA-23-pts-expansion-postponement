import FrontierResearch.Functions

/-! An arbitrary substitution can hide a product path only at a head
    belonging to a replaced variable. Use holes to remember those heads
    even when a reduction duplicates or discards an argument. -/
namespace FrontierResearch.Saturation
open Tm
universe u
variable {S : Type u} {m t x y a b f g A B : Tm S} {i j : Nat}

inductive AtHead (i : Nat) : Tm S → Prop
  | var : AtHead i (.var i)
  | app {r v} : AtHead i r → AtHead i (.app r v)

theorem AtHead.red (h : AtHead i t) (p : Red t x) : AtHead i x := by
  apply p.preserve (Q := AtHead i) _ h
  intro s z l d
  induction l generalizing z with
  | var => cases d; exact .var
  | app g ih =>
    cases d with
    | app r _ => exact .app (ih r)
    | beta => cases g

theorem AtHead.ren (h : AtHead i t) (r : Nat → Nat) : AtHead (r i) (t.ren r) := by
  induction h with
  | var => exact .var
  | app _ ih => exact .app ih

theorem AtHead.sub (h : AtHead i t) {σ : Nat → Tm S} (d : AtHead j (σ i)) :
    AtHead j (t.sub σ) := by
  induction h with
  | var => exact d
  | app _ ih => exact .app ih

abbrev Map := Nat → Option Nat
def up (ρ : Map) : Map
  | 0 => some 0
  | k+1 => (ρ k).map Nat.succ

/-- A missing index may stand for anything, including when it is
    applied to arguments. Kept indices must match under binders. -/
inductive Fits : Map → Tm S → Tm S → Prop
  | var {ρ : Map} {i j} : ρ i = some j → Fits ρ (.var i) (.var j)
  | hole {ρ : Map} {i m t} : ρ i = none → AtHead i m → Fits ρ m t
  | sort {ρ s} : Fits ρ (.sort s) (.sort s)
  | app {ρ f g a b} : Fits ρ f g → Fits ρ a b → Fits ρ (.app f a) (.app g b)
  | lam {ρ A X b c} : Fits ρ A X → Fits (up ρ) b c → Fits ρ (.lam A b) (.lam X c)
  | pi {ρ A X B Y} : Fits ρ A X → Fits (up ρ) B Y → Fits ρ (.pi A B) (.pi X Y)

variable {ρ τ : Map}

private theorem Fits.rename (h : Fits ρ t x) (r s : Nat → Nat)
    (e : ∀ i, τ (r i) = (ρ i).map s) : Fits τ (t.ren r) (x.ren s) := by
  have liftE {ρ τ : Map} {r s : Nat → Nat} (d : ∀ i, τ (r i) = (ρ i).map s) :
      ∀ i, up τ (under r i) = (up ρ i).map (under s) := by
    intro k
    cases k with
    | zero => rfl
    | succ k => simp only [under, up, d]; cases ρ k <;> rfl
  induction h generalizing τ r s with
  | var p => exact .var (by rw [e, p]; rfl)
  | hole p a => exact .hole (by rw [e, p]; rfl) (a.ren r)
  | sort => exact .sort
  | app _ _ l k => exact .app (l r s e) (k r s e)
  | lam _ _ l k => exact .lam (l r s e) (k _ _ (liftE e))
  | pi _ _ l k => exact .pi (l r s e) (k _ _ (liftE e))

private structure Matches (ρ τ : Map) (σ δ : Nat → Tm S) : Prop where
  keep : ∀ {i j}, ρ i = some j → Fits τ (σ i) (δ j)
  drop : ∀ {i}, ρ i = none → ∃ k, τ k = none ∧ AtHead k (σ i)

private theorem Matches.lifted {σ δ : Nat → Tm S} (e : Matches ρ τ σ δ) :
    Matches (up ρ) (up τ) (lift σ) (lift δ) := by
  constructor
  · intro i j g
    cases i with
    | zero => cases g; exact .var rfl
    | succ i =>
      simp only [up] at g
      cases p : ρ i with
      | none => rw [p] at g; cases g
      | some k =>
        rw [p] at g
        cases g
        exact (e.keep p).rename _ _ (fun _ => rfl)
  · intro i g
    cases i with
    | zero => cases g
    | succ i =>
      have d : ρ i = none := by simpa only [up, Option.map_eq_none_iff] using g
      obtain ⟨k, p, h⟩ := e.drop d
      exact ⟨k+1, by rw [up, p]; rfl, h.ren _⟩

private theorem Fits.subst (h : Fits ρ m t) {σ δ : Nat → Tm S} (e : Matches ρ τ σ δ) :
    Fits τ (m.sub σ) (t.sub δ) := by
  induction h generalizing τ σ δ with
  | var p => exact e.keep p
  | hole p a =>
    obtain ⟨_, d, k⟩ := e.drop p
    exact .hole d (a.sub k)
  | sort => exact .sort
  | app _ _ l k => exact .app (l e) (k e)
  | lam _ _ l k => exact .lam (l e) (k e.lifted)
  | pi _ _ l k => exact .pi (l e) (k e.lifted)

private theorem contract (h : Fits (up ρ) m t) (r : Fits ρ a b) :
    Fits ρ (m.inst a) (t.inst b) := by
  apply h.subst
  constructor
  · intro i j g
    cases i with
    | zero => cases g; exact r
    | succ i =>
      simp only [up] at g
      cases p : ρ i with
      | none => rw [p] at g; cases g
      | some k => rw [p] at g; cases g; exact .var p
  · intro i g
    cases i with
    | zero => cases g
    | succ i => exact ⟨i, by simpa only [up, Option.map_eq_none_iff] using g, .var⟩

/-- Simulate reductions outside holes. A head redex inside a hole
    may also consume an argument that was outside that hole. -/
theorem simulate (h : Fits ρ m t) (p : Red t x) : ∃ y, Red m y ∧ Fits ρ y x := by
  induction p generalizing m ρ with
  | refl => exact ⟨_, .refl, h⟩
  | trans _ _ i j =>
    obtain ⟨_, d, g⟩ := i h
    obtain ⟨_, e, u⟩ := j g
    exact ⟨_, d.trans e, u⟩
  | beta =>
    cases h with
    | hole n a => exact ⟨_, .refl, .hole n a⟩
    | app f a =>
      cases f with
      | hole n b => exact ⟨_, .refl, .hole n (.app b)⟩
      | lam _ v => exact ⟨_, .beta, contract v a⟩
  | app _ _ i j =>
    cases h with
    | hole n a => exact ⟨_, .refl, .hole n a⟩
    | app f a =>
      obtain ⟨_, d, g⟩ := i f
      obtain ⟨_, e, u⟩ := j a
      exact ⟨_, .app d e, .app g u⟩
  | lam _ _ i j =>
    cases h with
    | hole n a => exact ⟨_, .refl, .hole n a⟩
    | lam A b =>
      obtain ⟨_, d, g⟩ := i A
      obtain ⟨_, e, u⟩ := j b
      exact ⟨_, .lam d e, .lam g u⟩
  | pi _ _ i j =>
    cases h with
    | hole n a => exact ⟨_, .refl, .hole n a⟩
    | pi A B =>
      obtain ⟨_, d, g⟩ := i A
      obtain ⟨_, e, u⟩ := j B
      exact ⟨_, .pi d e, .pi g u⟩

def skipFirst : Map
  | 0 => none
  | i+1 => some i

theorem instanceFits (m a : Tm S) : Fits skipFirst m (m.inst a) := by
  have aux {ρ : Map} {σ : Nat → Tm S}
      (e : ∀ i j, ρ i = some j → σ i = var j) (b : Tm S) : Fits ρ b (b.sub σ) := by
    have step {ρ : Map} {σ : Nat → Tm S} (e : ∀ i j, ρ i = some j → σ i = var j) :
        ∀ i j, up ρ i = some j → lift σ i = var j := by
      intro i j g
      cases i with
      | zero => cases g; rfl
      | succ i =>
        rw [up] at g
        cases p : ρ i with
        | none => rw [p] at g; cases g
        | some k => rw [p] at g; cases g; rw [lift, e i k p]; rfl
    induction b generalizing ρ σ with
    | var i =>
      rw [sub]
      cases p : ρ i with
      | none => exact .hole p .var
      | some j => rw [e i j p]; exact .var p
    | sort => exact .sort
    | app _ _ i j => exact .app (i e) (j e)
    | lam _ _ i j => exact .lam (i e) (j (step e))
    | pi _ _ i j => exact .pi (i e) (j (step e))
  apply aux
  intro i j p
  cases i with
  | zero => cases p
  | succ i => cases p; rfl

end FrontierResearch.Saturation
