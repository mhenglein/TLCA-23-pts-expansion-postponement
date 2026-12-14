import FrontierResearch.DependentSpineBuild

namespace FrontierResearch.DependentSpine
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
open Uniqueness (Functional view piParts)
open DependentTransport (Matchable)
open DependentDomain (Fit Firm Apart)
open ClosedReturn (Lost)
open Companion (HasOne)
open Demand (Uses)
open TwinStream (Head)
open HeadFrame (mapHead Ready)
variable {J K M N : Nat → Prop} {w : Bool}

/-- At an application the critical alternatives concern every
    presentation of this function at the intended product up to β. -/
def Exposure (P : Spec S) (Γ : List (Tm S)) (f A B : Tm S) :=
  ∃ D₀ C p, R P Γ f (pi D₀ C) ∧ Conv (pi A B) (pi D₀ C) ∧ R P Γ (pi D₀ C) (sort p)

def OpenCall (P : Spec S) (Γ : List (Tm S)) (f a : Tm S) :=
  ∃ A B, Miss P Γ f a A B ∧
    (Exposure P Γ f A B ∨ (¬ Exposure P Γ f A B ∧ ∃ g b, f = app g b))

def RuleLoss (P : Spec S) (Γ : List (Tm S)) (A b : Tm S) :=
  ∃ T p s t, R P Γ A (sort p) ∧ P.rule p s t ∧ Clash P (A :: Γ) b T s ∧
    ∀ {U q}, R P (A :: Γ) b U → Conv T U → R P (A :: Γ) U (sort q) →
      ∀ u, ¬ P.rule p q u

theorem RuleLoss.notTotal (h : RuleLoss P Γ A b) : ¬ Uniqueness.Products P := by
  obtain ⟨_, p, _, _, _, _, v, k⟩ := h
  obtain ⟨_, q, z, c, y, _⟩ := v.alternative
  intro t
  obtain ⟨_, g⟩ := t p q
  exact k z c y _ g

/-- One site, in the actual tree with additional first-product children. -/
inductive Trouble (P : Spec S) : List (Tm S) → Tm S → Prop where
  | call {Γ : List (Tm S)} {f a : Tm S} : OpenCall P Γ f a → Trouble P Γ (app f a)
  | rule {Γ : List (Tm S)} {A b : Tm S} : RuleLoss P Γ A b → Trouble P Γ (lam A b)
  | left {Γ : List (Tm S)} {f a : Tm S} : Trouble P Γ f → Trouble P Γ (app f a)
  | right {Γ : List (Tm S)} {f a : Tm S} : Trouble P Γ a → Trouble P Γ (app f a)
  | dom {Γ : List (Tm S)} {w : Bool} {A b : Tm S} : Trouble P Γ A → Trouble P Γ (bind w A b)
  | body {Γ : List (Tm S)} {w : Bool} {A b : Tm S} {s : S} : R P Γ A (sort s) → Trouble P (A :: Γ) b → Trouble P Γ (bind w A b)
  | extra {Γ : List (Tm S)} {w : Bool} {A b X Y : Tm S} {s : S} : R P Γ A (sort s) → Head A (pi X Y) →
      Trouble P Γ (pi X Y) → Trouble P Γ (bind w A b)

theorem Trouble.notEP (v : Trouble P Γ m) : ¬ EP P := by
  induction v with
  | call h => obtain ⟨_, _, n, _⟩ := h; exact n.notEP
  | rule h => obtain ⟨_, _, _, _, _, _, n, _⟩ := h; exact n.notEP
  | left _ i | right _ i | dom _ i | body _ _ i | extra _ _ _ i => exact i

def Stock (P : Spec S) (Γ : List (Tm S)) (J : Nat → Prop) :=
  ∀ {i T}, Lookup Γ i T → J i → ∃ X Y s, Head T (pi X Y) ∧ R P Γ (pi X Y) (sort s)

theorem Stock.smaller (g : Stock P Γ J) (l : ∀ i, K i → J i) : Stock P Γ K :=
  fun {_ _} h v => g h (l _ v)

theorem Stock.up (g : Stock P Γ J) (x : R P Γ A (sort s)) (l : ∀ i, K (i+1) → J i)
    (z : K 0 → ∃ X Y p, Head A (pi X Y) ∧ R P Γ (pi X Y) (sort p)) :
    Stock P (A :: Γ) K := by
  intro i T k h
  cases k with
  | zero =>
    obtain ⟨_, _, _, d, u⟩ := z h
    exact ⟨_, _, _, d.ren _, .wk u x⟩
  | succ q =>
    obtain ⟨_, _, _, d, u⟩ := g q (l _ h)
    exact ⟨_, _, _, d.ren _, .wk u x⟩

theorem openAt (g : Stock P Γ J) (k : ∀ i, f = var i → J i)
    (v : Miss P Γ f a A B) : OpenCall P Γ f a := by
  refine ⟨_, _, v, ?_⟩
  by_cases e : Exposure P Γ f A B
  · exact .inl e
  refine .inr ⟨e, ?_⟩
  obtain ⟨_, x, c, _⟩ := v.left
  cases f with
  | var i =>
    cases view v.fn with
    | varAt l y =>
      obtain ⟨_, _, _, h, u⟩ := g l (k i rfl)
      exact (e ⟨_, _, _, .reduce rfl ((valid x).vars l) h.red,
        y.symm.trans (.red h.red), u⟩).elim
  | lam =>
    obtain ⟨_, _, h, b, u⟩ := Repair.generation x
    exact (e ⟨_, _, _, .abs b u, c.trans (.symm (.red h)), u⟩).elim
  | app => exact ⟨_, _, rfl⟩
  | pi =>
    cases view v.fn with
    | prod _ _ _ w =>
      obtain ⟨_, _, z, _⟩ := (NF.sort.down w.symm).pi_inv
      cases z
  | sort =>
    cases view v.fn with
    | ax _ w =>
      obtain ⟨_, _, z, _⟩ := (NF.sort.down w.symm).pi_inv
      cases z


end FrontierResearch.DependentSpine
