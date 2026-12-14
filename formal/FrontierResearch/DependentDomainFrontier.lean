import FrontierResearch.DependentDomainTransfer

namespace FrontierResearch.DependentDomain
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open LambdaInput (Cofinal)
open NormalTelescope (prod feed skip dummy system)
open NormalReturn (arr)
open SupplyReturn (Raised Suffix Right layer LayerMap)
open SortWitness (NoPi NoSort)
variable {F G : Tm S → Prop} {o h : Nat}

open Uniqueness (Functional)
open ClosedReturn (Lost)

/-- A finite chain of independent arrow exposures. At the far end a
    product is possible but every independent arrow is impossible. -/
inductive Barrier : Tm S → Prop where
  | forced {X A B : Tm S} : Red X (pi A B) → (∀ D Y, ¬ Red X (arr D Y)) → Barrier X
  | step {X D Y : Tm S} : Red X (arr D Y) → Barrier Y → Barrier X

theorem Barrier.back (v : Barrier Y) (r : Red X Y) : Barrier X := by
  cases v with
  | step g y => exact .step (r.trans g) y
  | forced h p =>
    refine .forced (r.trans h) ?_
    intro D T u
    obtain ⟨_, l, k⟩ := ((Conv.red r).symm.trans (.red u)).join
    obtain ⟨C, E, rfl, _, b⟩ := k.pi_inv
    have w := Thin.through (ρ := id) (τ := fun i => Nat.succ (Nat.pred i)) b
      (by rw [ren_ren, ren_ren]; rfl)
    rw [Spines.renId] at w
    apply p C (E.ren Nat.pred)
    unfold arr
    rw [ren_ren, ← w]
    exact l

theorem independentCofinal (v : Valid P .only Γ) (c : Cofinal P Γ (arr A B)) :
    Cofinal P Γ B := by
  intro V r
  obtain ⟨_, _, k, y⟩ := c (.pi .refl (r.ren Nat.succ))
  obtain ⟨_, _, rfl, _, b⟩ := k.pi_inv
  obtain ⟨_, x⟩ := codomain y
  have t := b.ren Nat.pred
  rw [Thin.lower] at t
  exact ⟨_, _, t, Thin.drop v x b⟩

/-- In a nonfunctional specification we may lose the sufficient
    condition for retyping at a second sort, even with R sortings. -/
inductive Shortage (P : Spec S) (Γ : List (Tm S)) : Tm S → Prop where
  | endAt {X V : Tm S} : Red X V →
      (∀ {U s}, Red V U → R P Γ U (sort s) → ¬ Firm P U) → Shortage P Γ X
  | step {X D Y : Tm S} : Red X (arr D Y) → Shortage P Γ Y → Shortage P Γ X

theorem Shortage.back (v : Shortage P Γ Y) (r : Red X Y) : Shortage P Γ X := by
  cases v with
  | step g y => exact .step (r.trans g) y
  | endAt g y => exact .endAt (r.trans g) y

theorem Shortage.loss (v : Shortage P Γ X) (w : Valid P .only Γ) (f : Functional P) :
    ¬ Cofinal P Γ X := by
  induction v with
  | endAt r bad =>
    intro c
    obtain ⟨_, _, d, x⟩ := c r
    exact bad d x (.functional f)
  | step r _ i => exact fun c => i (independentCofinal w (c.red r))

def Clear (P : Spec S) (Γ : List (Tm S)) (X : Tm S) :=
  (¬ Barrier X) ∧ (¬ Shortage P Γ X)

theorem Clear.red (w : Clear P Γ X) (r : Red X Y) : Clear P Γ Y :=
  ⟨fun h => w.1 (h.back r), fun h => w.2 (h.back r)⟩

theorem Clear.next {D : Tm S} (w : Clear P Γ X) (r : Red X (arr D Y)) : Clear P Γ Y :=
  ⟨fun h => w.1 (.step r h), fun h => w.2 (.step r h)⟩

def Kept (P : Spec S) (Γ : List (Tm S)) (X : Tm S) :=
  Clear P Γ X ∧ Firm P X ∧ ∃ s, R P Γ X (sort s)

theorem Clear.find (w : Clear P Γ X) : ∃ Y, Red X Y ∧ Kept P Γ Y := by
  apply Classical.byContradiction
  exact fun n => w.2 (.endAt .refl (fun r x u => n ⟨_, r, w.red r, u, _, x⟩))

/-- Coinduction with a concrete invariant. We do not construct a
    possibly infinite term or recurse on the length of an arrow path. -/
theorem kept (P : Spec S) (Γ : List (Tm S)) : RangeOk P Γ (Kept P Γ) := by
  rintro X ⟨w, u, _, y⟩
  refine .typ u ?_ y
  by_cases p : ∃ D Y, Red X (arr D Y)
  · obtain ⟨_, _, r⟩ := p
    obtain ⟨_, t, k⟩ := (w.next r).find
    exact .inr ⟨_, _, r.trans (.pi .refl (t.ren Nat.succ)), k⟩
  · exact .inl fun r => w.1 (.forced r (fun _ _ v => p ⟨_, _, v⟩))

theorem Clear.ready (w : Clear P Γ X) : ∃ Y, Red X Y ∧ endpoints P Γ Y := by
  obtain ⟨_, r, u⟩ := w.find
  exact ⟨_, r, _, kept P Γ, u⟩

theorem functionalClear (f : Functional P) (c : Cofinal P Γ X) (n : ¬ Barrier X) :
    Clear P Γ X := by
  obtain ⟨_, _, _, y⟩ := c .refl
  exact ⟨n, fun h => h.loss (valid y) f c⟩

end FrontierResearch.DependentDomain
