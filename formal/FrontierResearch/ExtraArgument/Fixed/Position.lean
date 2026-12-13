import FrontierResearch.ExtraArgument.Fixed.Sharp

/-! Allow x at any position. Later declarations do not change
    either existential typing judgment. -/
namespace FrontierResearch.ExtraArgument.Fixed
open Tm Regular Uniqueness
open PairWitness (up)
open HeadCall (CanType)
variable {Γ Δ Ξ : List T} {U A : T} {p s : S} {i : Nat}

private theorem shifted (u : R Θ Γ U (sort p)) (a : R Θ Γ A (sort s)) :
    (Wants (A :: Γ) (up U) ↔ Wants Γ U) ∧ (Supplies (A :: Γ) (up U) ↔ Supplies Γ U) := by
  refine ⟨⟨fun h => (wants u).mpr (lower u a h),?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨_,c,d⟩
    exact ⟨_,Spines.convRen c Nat.succ,.wk d (Subject.sound a)⟩
  · rintro ⟨_,l,d⟩
    have t := l.ren Nat.pred
    unfold up at t
    rw [Thin.lower] at t
    exact ⟨_,t,Thin.drop (valid u) d l⟩
  · rintro ⟨_,l,d⟩
    exact ⟨_,l.ren Nat.succ,.wk d a⟩

private theorem entry (v : Valid Θ .only (Ξ ++ U :: Δ)) :
    ∃ X t, Lookup (Ξ ++ U :: Δ) Ξ.length X ∧ R Θ (Ξ ++ U :: Δ) X (sort t) ∧
    (Wants (Ξ ++ U :: Δ) X ↔ Ordinary Δ U) ∧ (Supplies (Ξ ++ U :: Δ) X ↔ Answer Δ U) := by
  induction Ξ with
  | nil =>
    obtain ⟨_,u⟩ := ProductHead.previous (v.vars .zero)
    have g := shifted u u
    exact ⟨_,_,.zero,.wk u u,g.1.trans (wants u),g.2.trans (Early.demand gate u).symm⟩
  | cons A Ξ ih =>
    obtain ⟨_,a⟩ := ProductHead.previous (v.vars .zero)
    obtain ⟨_,_,l,x,b,c⟩ := ih (valid a)
    have g := shifted x a
    exact ⟨_,_,.succ l,.wk x a,g.1.trans b,g.2.trans c⟩

def atIndex (i : Nat) : T := lam Rr (var (i+1))

theorem atLookup (v : Valid Θ .only Γ) (l : Lookup Γ i U) (u : R Θ Γ U (sort p)) :
    ((∃ X, D Θ Γ (atIndex i) X) ↔ Wants Γ U) ∧
    (CanType Θ Γ (atIndex i) ↔ Supplies Γ U) := by
  have a := v.sorts gate.start
  have g := shifted u a
  constructor
  · constructor
    · rintro ⟨_,d⟩
      cases view d with
      | abs h b _ =>
        cases view b with
        | prod x y w _ =>
          cases view x with
          | ax ax t =>
            cases sortEq t
            cases gate.only ax
            cases gate.force w
            cases view h with
            | varAt k c =>
              cases lookupEq k (.succ l)
              exact g.1.mp ⟨_,c,y⟩
    · rintro ⟨_,c,d⟩
      have z := Has.conv rfl (Subject.sound (v.vars l)) d c
      have b := Subject.sound a
      exact ⟨_,.abs (.wk z b) (.prod b (.wk d b) gate.left)⟩
  · constructor
    · rintro ⟨_,h⟩
      obtain ⟨_,_,_,b,k⟩ := Repair.generation h
      obtain ⟨_,_,x,y,w⟩ := Pair.form k
      cases view (Subject.sound x) with
      | ax ax t =>
        cases sortEq t
        cases gate.only ax
        cases gate.force w
        exact g.2.mp ⟨_,Pair.varInv b (.succ l),y⟩
    · rintro ⟨_,r',d⟩
      have z := Has.reduce rfl (v.vars l) r'
      exact ⟨_,.abs (.wk z a) (.prod a (.wk d a) gate.left)⟩

theorem position (v : Valid Θ .only (Ξ ++ U :: Δ)) :
    ((∃ X, D Θ (Ξ ++ U :: Δ) (atIndex Ξ.length) X) ↔ Ordinary Δ U) ∧
    (CanType Θ (Ξ ++ U :: Δ) (atIndex Ξ.length) ↔ Answer Δ U) := by
  obtain ⟨_,_,l,x,b,c⟩ := entry v
  have t := atLookup v l x
  exact ⟨t.1.trans b,t.2.trans c⟩

theorem arbitraryPosition :
    (∀ {Δ U Ξ X}, Valid Θ .only (Ξ ++ U :: Δ) →
      D Θ (Ξ ++ U :: Δ) (atIndex Ξ.length) X →
      CanType Θ (Ξ ++ U :: Δ) (atIndex Ξ.length)) ↔ SharpTest := by
  rw [← fixedSharp]
  constructor
  · intro h Γ X v d
    cases Γ with
    | nil =>
      cases view d with
      | abs k _ _ =>
        cases view k with
        | varAt l _ => cases l with | succ p => cases p
    | cons U Δ => exact h (Ξ := []) (U := U) (Δ := Δ) v d
  · intro h Δ U Ξ X v d
    obtain ⟨_,k⟩ := (position v).1.mp ⟨_,d⟩
    have prefixValid : Valid Θ .only (U :: Δ) := by
      clear d
      induction Ξ with
      | nil => exact v
      | cons A Ξ ih =>
        obtain ⟨_,u⟩ := ProductHead.previous (v.vars .zero)
        exact ih (valid u)
    exact (position v).2.mpr (h prefixValid k)

end FrontierResearch.ExtraArgument.Fixed
