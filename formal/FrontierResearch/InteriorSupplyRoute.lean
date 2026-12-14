import FrontierResearch.InteriorSupplyCut

namespace FrontierResearch.InteriorSupply
open Tm Regular
open NormalTelescope (Rules Tel)
open ExtraArgument.Fixed (NF)
open ActualIdentity (Cut copy old)
universe u
variable {S : Type u} {P : Spec S} {Δ Z Ξ : List (Tm S)} {e p t : S} {A X V E G : Tm S}
  {u v a g h r x y z : Tm S} {k : Nat}

def Along (Z : List (Tm S)) (E X : Tm S) :=
  ∃ Δ Ξ, Z = Δ ++ Ξ ∧ X = side Z E (stage Δ var E) ∧ Red (copy Z E) (stage Δ var E)

def At (Z : List (Tm S)) (E X V : Tm S) :=
  ∃ Δ A Ξ, Z = Δ ++ A :: Ξ ∧ X = side Z E (stage (Δ ++ [A]) var E) ∧
    V = side Z E (stage Δ var E) ∧ Red (copy Z E) (stage (Δ ++ [A]) var E) ∧
    Red (copy Z E) (stage Δ var E)

theorem next (z : Tel P Z) (v : NF E) (h : Along Z E X) (a : Erasing.One X V) :
    At Z E X V := by
  obtain ⟨Δ, Ξ, eq, rfl, t⟩ := h
  rcases splitList Δ with rfl | ⟨Δ, A, rfl⟩
  · rw [done] at a
    have y := z.normalProd v
    exact (ActualIdentity.noStep (.pi y (y.ren _)) a).elim
  rw [List.append_assoc, List.singleton_append] at eq
  have k := atSlot (Δ := Δ) (A := A) (Ξ := Ξ) (eq ▸ z) v
  exact ⟨Δ, A, Ξ, eq, rfl, (sideCut z v k).unique a, t, t.trans k.one.red⟩

theorem along (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) (v : NF E)
    (h : Red (old Z E) X) : Along Z E X := by
  have first : Along Z E (old Z E) := by
    refine ⟨Z, [], (List.append_nil _).symm, ?_, ?_⟩ <;> rw [start r z x]
    · rfl
    · exact .refl
  apply Erasing.iterate (G := Along Z E) _ h first
  intro _ _ a g
  obtain ⟨Δ, A, Ξ, eq, _, k, _, p⟩ := next z v g a
  exact ⟨Δ, A :: Ξ, eq, k, p⟩

theorem index (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) (v : NF E)
    (h : Red (old Z E) X) (u : Cut X V) : At Z E X V :=
  next z v (along r z x v h) u.one

end FrontierResearch.InteriorSupply
