import FrontierResearch.DependentSpineChain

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
open FinitePlan (Node)
variable {z : Site P} {x y : Node S}

open ClosedReturn (Long Eligible test LongTail Data)
variable {lo n : Nat}

def Unending (P : Spec S) (x : Node S) :=
  ∀ g : Policy P, Admissible g → Run g x

theorem Unending.notEP (h : Unending P x) : ¬ EP P := by
  obtain ⟨path, _, k⟩ := h _ firstProducts
  have u := (k 0).2.1.missing
  exact fun ep => u.2.2 (Repair.exactSort (Repair.drop (ep _ _ _ u.2.1)))

theorem restricted (r : Rules P e) (d : Data P e L b a)
    (u : Red (test e L (lam L b) a) V) (h : ¬ R P [] V (sort e)) :
    Trouble P [] V ∧ Unending P ⟨[], V, e⟩ := by
  have t := (ClosedReturn.toFixed r d).invoke
  have z := Subject.reduction (Subject.sound t) u
  exact ⟨closed z h, fun _ g => run g ⟨valid t, z, h⟩⟩

theorem atRound (r : Rules P e) (d : Data P e L b a)
    (h : ¬ R P [] (Delay.advance n (test e L (lam L b) a)) (sort e)) :
    6 ≤ n ∧ Trouble P [] (Delay.advance n (test e L (lam L b) a)) ∧
      Unending P ⟨[], Delay.advance n (test e L (lam L b) a), e⟩ :=
  ⟨Nat.lt_of_not_ge (fun u => h (ClosedReturn.firstFive r d n u)),
    restricted r d (Budget.later (Nat.zero_le n) _) h⟩

def Forever (P : Spec S) (e : S) (lo : Nat) :=
  ∃ L b a, Long P e lo L b a ∧ Eligible P e L b a ∧
    ∃ n, 6 ≤ n ∧ ∀ {V}, Red (Delay.advance n (test e L (lam L b) a)) V →
      Unending P ⟨[], V, e⟩

theorem forever (r : Rules P e) (h : LongTail P e lo) : Forever P e lo := by
  obtain ⟨_, _, _, l, u, n, t, v⟩ := h
  refine ⟨_, _, _, l, u, n, t, ?_⟩
  intro V k
  exact (restricted r u.2.1 ((Budget.later (Nat.zero_le n) _).trans k) (v k _)).2

theorem Forever.notEP (h : Forever P e lo) : ¬ EP P := by
  obtain ⟨_, _, _, _, _, _, _, u⟩ := h
  exact (u .refl).notEP

theorem universal (lo : Nat) :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ Forever system none lo :=
  ⟨fun h => forever NormalTelescope.rules ((ClosedReturn.universalLongTail lo).mp h),
    fun h t => h.notEP (NormalTelescope.systemEP t)⟩

theorem single (lo : Nat) :
    (¬ EP Delay.P) ↔ Forever Delay.P () lo :=
  ⟨fun h => forever NormalTelescope.starRules ((ClosedReturn.singleLongTail lo).mp h),
    Forever.notEP⟩


end FrontierResearch.DependentSpine
