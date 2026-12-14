import FrontierResearch.InteriorSupplyTransport

namespace FrontierResearch.InteriorSupply
open Tm Regular
open NormalTelescope (Rules Tel Supply prod abs skip finish)
open ExtraArgument.Fixed (NF)
open SingleChange (SomeSort)
open ClosedReturn (Lost)
open ActualIdentity (copy)
open HeadCall (Recover)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ Ξ₁ Ξ₂ : List (Tm S)} {e t : S} {U W E : Tm S}
  {v b d g h m n r w x y z : Tm S} {σ : Nat → Tm S} {j k l : Nat}

def residual (Δ : List (Tm S)) (σ : Nat → Tm S) (E : Tm S) :=
  (abs Δ E).sub (skip Δ σ)

theorem contractum (Δ : List (Tm S)) (σ : Nat → Tm S) (E : Tm S) :
    (inner Δ σ E).inst (σ Δ.length) = residual Δ σ E := by
  unfold inner residual
  have k : σ Δ.length = skip Δ σ 0 := by simp [skip]
  rw [k, finish]

theorem prescribed (r : Rules P e) (z : Tel P (Δ ++ Ξ))
    (d : Supply P (Δ ++ Ξ) Γ σ) (x : R P (Δ ++ Ξ) E (sort e)) :
    D P Γ (residual Δ σ E) ((prod Δ (sort e)).sub (skip Δ σ)) :=
  transport (Subject.sound (abstracted r z x (z.valid.sorts r.ax))) (earlierMap (d.ordinary z))

theorem permanent (r : Rules P e) (z : Tel P (Δ ++ Ξ))
    (d : Supply P (Δ ++ Ξ) Γ σ) (x : R P (Δ ++ Ξ) E (sort e))
    (h : Lost P Γ (stage Δ σ E)) : NoPrefix P Γ Δ σ (residual Δ σ E) := by
  have k := prescribed r z d x
  have w := youngerMap (d.ordinary z)
  apply noPrefix (younger d) w k
  rintro ⟨_, g, _, y⟩
  obtain ⟨_, l⟩ := ProductHead.someSort y (Subject.reduction (transportFeed (younger d) w k).1 g)
  exact h g _ l

theorem NoPrefix.bare (h : NoPrefix P Γ Δ σ m) : ¬ Recover P Γ m :=
  h (Ξ₁ := Δ) (Ξ₂ := []) (List.append_nil _).symm

theorem NoPrefix.reduced (h : NoPrefix P Γ Δ σ m) (r : Red m n) :
    NoPrefix P Γ Δ σ n := by
  rintro U W eq ⟨_, t, v⟩
  exact h eq ⟨_, (NormalTelescope.feedRed W (skip U σ) r).trans t, v⟩

theorem boundary (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) (v : NF E)
    (d : Supply P Z Γ σ) (j : Red (copy Z E) (stage Δ var E)) :
    Recover P (Γ ++ [prod Z E, side Z E (stage Δ var E)]) (probe e Z Γ σ) ↔
      SomeSort P Γ (stage Δ σ E) := by
  have b := probeAt r z x ((ActualIdentity.copied r z x (z.valid.sorts r.ax) v).all j) d j
  rwa [specialize] at b

end FrontierResearch.InteriorSupply
