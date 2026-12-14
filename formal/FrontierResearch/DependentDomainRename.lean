import FrontierResearch.DependentDomainRead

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

/-- Allow an arbitrary renaming. A replacement convertible to a
    weakened term may use the new binder in a discarded position. -/
structure Rename (P : Spec S) (F : Tm S → Prop) (Z Γ : List (Tm S)) (ρ : Nat → Nat) : Prop where
  valid : Valid P .only Γ
  good : RangeOk P Γ F
  map : MapTo P .ordinary Z Γ (fun i => var (ρ i))
  get : ∀ {i T}, Lookup Z i T → Result P F Γ (var (ρ i)) (T.ren ρ)

theorem Rename.sound (w : Rename P F Z Γ ρ) (x : R P Z m T) :
    D P Γ (m.ren ρ) (T.ren ρ) := by
  rw [ren_as_sub, ren_as_sub]
  exact transport (Subject.sound x) w.map

theorem Rename.older (w : Rename P F (A :: Z) Γ ρ) :
    Rename P F Z Γ (fun i => ρ (i+1)) where
  valid := w.valid
  good := w.good
  map := Regular.tail w.map
  get h := by
    have g := w.get (.succ h)
    rwa [ren_ren] at g

theorem raisedEq (T : Tm S) (ρ : Nat → Nat) :
    (sh T).ren (under ρ) = sh (T.ren ρ) := by
  unfold sh
  rw [ren_ren, ren_ren]
  rfl

theorem Rename.up (w : Rename P F Z Γ ρ) (a : R P Z A (sort p))
    (u : Patch F (A.ren ρ) X) (x : R P Γ X (sort s)) :
    Rename P (Raised F) (A :: Z) (X :: Γ) (under ρ) where
  valid := w.valid.extend x
  good := RangeOk.up w.good x
  map := by
    have y := Subject.sound x
    refine ⟨(Regular.valid y).extend y, ?_⟩
    intro i T l
    rw [← ren_as_sub]
    cases l with
    | zero =>
      rw [raisedEq]
      exact .conv rfl (.start y) (.wk (w.sound a) y) (Spines.convRen u.conv.symm _)
    | succ h =>
      have t := w.map.vars h
      rw [← ren_as_sub] at t
      rw [raisedEq]
      exact .wk t y
  get l := by
    cases l with
    | zero =>
      rw [raisedEq]
      exact ⟨_, u.up, .start x⟩
    | succ h =>
      obtain ⟨_, r, y⟩ := w.get h
      rw [raisedEq]
      exact ⟨_, r.up, .wk y x⟩

theorem identity (w : RangeOk P Γ F) (v : Valid P .only Γ) : Rename P F Γ Γ id where
  valid := v
  good := w
  map := by
    refine ⟨⟨fun h => Subject.sound (v.sorts h), fun h => Subject.sound (v.vars h)⟩, ?_⟩
    intro i T h
    rw [← ren_as_sub, Spines.renId]
    exact Subject.sound (v.vars h)
  get h := by
    rw [Spines.renId]
    exact ⟨_, .same _, v.vars h⟩


end FrontierResearch.DependentDomain
