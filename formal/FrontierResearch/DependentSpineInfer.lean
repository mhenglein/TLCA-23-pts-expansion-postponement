import FrontierResearch.DependentSpineSite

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

theorem abstr (y : R P Γ A (sort p)) (r : P.rule p s t)
    (b₀ : D P (A :: Γ) b B) (z : D P (A :: Γ) B (sort s))
    (k : HasOne P (A :: Γ) b B) (c : Conv (pi A B) T)
    (u : ¬ Trouble P Γ (lam A b)) : HasOne P Γ (lam A b) T := by
  by_cases m : ∃ U q r, R P (A :: Γ) b U ∧ Conv B U ∧ R P (A :: Γ) U (sort q) ∧
      P.rule p q r
  · obtain ⟨_, _, _, x, h, w, g⟩ := m
    have l := Has.prod y w g
    exact ⟨_, .abs x l, c.symm.trans (Uniqueness.piCod _ h), .inr ⟨_, l⟩⟩
  apply False.elim
  apply u
  refine .rule ⟨_, _, _, _, y, r, ⟨b₀, z, k, ?_⟩, ?_⟩
  · exact fun x h w => m ⟨_, _, _, x, h, w, r⟩
  · exact fun x h w _ g => m ⟨_, _, _, x, h, w, g⟩

def Obtain (P : Spec S) (m : Tm S) (J : Nat → Prop) :=
  ∀ {Γ T}, D P Γ m T → Valid P .only Γ → Stock P Γ J →
    (¬ Trouble P Γ m) → HasOne P Γ m T

theorem obtainBind (d : D P Γ (bind w A b) T) (v : Valid P .only Γ)
    (g : Stock P Γ J) (u : ¬ Trouble P Γ (bind w A b))
    (l : ∀ i, K i → J i) (r : ∀ i, M (i+1) → J i)
    (z : M 0 → ∀ {p}, R P Γ A (sort p) →
      ∃ X Y s, Head A (pi X Y) ∧ R P Γ (pi X Y) (sort s))
    (m : Obtain P A K) (n : Obtain P b M) :
    HasOne P Γ (bind w A b) T := by
  have dom {p} (a₀ : D P Γ A (sort p)) : R P Γ A (sort p) :=
    atSort (m a₀ v (g.smaller l) (fun h => u (.dom h)))
  have body {p E} (y : R P Γ A (sort p)) (k : D P (A :: Γ) b E) :
      HasOne P (A :: Γ) b E :=
    n k (v.extend y) (g.up y r (fun h => z h y)) (fun h => u (.body y h))
  cases w
  · change D P Γ (pi A b) T at d
    cases view d with
    | prod x h rule c =>
      have y := dom x
      exact ⟨_, .prod y (atSort (body y h)) rule, c.symm, .inl ⟨_, rfl⟩⟩
  · change D P Γ (lam A b) T at d
    cases view d with
    | abs a₀ t c =>
      cases view t with
      | prod x h rule _ => exact abstr (dom x) rule a₀ h (body (dom x) a₀) c u

theorem Record.infer (x : Record m J) : Obtain P m J := by
  induction x with
  | var =>
    intro Γ T d v _ _
    cases view d with
    | varAt l c =>
      obtain ⟨_, y⟩ := FailedReturn.assigned v l
      exact ⟨_, v.vars l, c.symm, .inr ⟨_, y⟩⟩
  | sort =>
    intro Γ T d v _ _
    cases view d with
    | ax r c => exact ⟨_, v.sorts r, c.symm, .inl ⟨_, rfl⟩⟩
  | app _ _ i j =>
    intro Γ T d v g u
    cases view d with
    | app y z c =>
      have k := i y v (g.smaller (fun _ t => .inr (.inl t))) (fun h => u (.left h))
      have l := j z v (g.smaller (fun _ t => .inr (.inr t))) (fun h => u (.right h))
      apply redirect _ c
      exact Classical.byContradiction fun b => u
        (.call (openAt g (fun _ e => .inl e) ⟨y, z, k, l, b⟩))
  | idle _ _ t i j =>
    intro Γ T d v g u
    exact obtainBind d v g u (fun _ y => .inl y) (fun _ y => .inr y)
      (fun y => (t y).elim) i j
  | live _ _ h _ i j k =>
    intro Γ T d v g u
    refine obtainBind d v g u (fun _ y => .inl y) (fun _ y => .inr (.inl y)) ?_ i j
    intro _ p y
    exact ⟨_, _, _, h, atSort (k (Subject.reduction (Subject.sound y) h.red) v
      (g.smaller (fun _ a => .inr (.inr a))) (fun a => u (.extra y h a)))⟩


end FrontierResearch.DependentSpine
