import FrontierResearch.DependentReadRecord
import FrontierResearch.PredicateHeadFinal

namespace FrontierResearch.DependentRead
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules Tel Supply applyConv prod feed closed closedRen closeProd tail)
open BareResult (Bare)
open Uniqueness (Functional)
open VisibleArgument (Matches AtHead)
open NormalReturn (arr)
open HeadCall (CanType)
open ExtraArgument.Fixed (NF)
open Uniqueness (view piParts)
open FreshApplied (Fresh Chain)
open VisibleArgument (Seen)
open Delay (advance)
open SingleChange (SomeSort)
open ActualIdentity (ident Crossing)
open PredicateBinder (delay)
open TwoActual (sample Input)
open ClosedReturn (Lost)
open MarkedStop (Hide)
open PolyReturn (push pushSub pushSucc pushZero point restore)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p q s t o : S}
  {A B C L X Y T U V W I E F G M N D₀ J K O R₀ : Tm S}
  {p₀ u v a b c d f g h m n r w x y z : Tm S} {args rest : List (Tm S)}
  {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat} {i j k l lo : Nat}
  {path : Address} {μ ν : Nat → Option Address}

/-- Keep the entire subject after replacing a variable, even if several
    applications later a product formation must match its inferred type. -/
theorem common (w : Fresh P e) (h : Family P e Y) (c : Conv X (arr Y Y))
    (x : R P [X] C (sort s)) (y : R P [] m (arr Y Y)) :
    R P [] (C.inst m) (sort s) := by
  obtain ⟨_, r, t⟩ := replace w (prefixArrow w (formed w h) h) c y x
  rwa [r.fromSort] at t

theorem shift (w : Fresh P e) (h : Family P e Y) (c : Conv X (arr Y Y))
    (x : R P [X] C (sort s))
    (y : ∀ {m}, Red (delay X (ident Y)) m → R P [] m (arr Y Y))
    (r : Red X V) :
    R P [] (C.inst (delay V (ident Y))) (sort s) :=
  common w h c x (y (.app (.lam r .refl) .refl))

theorem excludes (w : Fresh P e) (d : Crossing P e Y C X V) :
    ¬ Family P e Y := by
  intro h
  obtain ⟨_, z⟩ := d.rest
  exact d.plugged .refl _ (common w h (.red (d.step.one.red.trans z.red)) d.body
    (ActualIdentity.identity w.base d.domain))

def Fits (P : Spec S) (e : S) (Γ : List (Tm S)) (a T : Tm S) :=
  ∃ B, Family P e B ∧ Conv T B ∧ R P Γ a B

def Accept (P : Spec S) (e : S) (Γ : List (Tm S)) (a T : Tm S) :=
  Fits P e Γ a T ∨ PolyReturn.Accept P e Γ a T

theorem Accept.replace (v : Accept P e Γ a A) (w : Fresh P e) (r : Red A X)
    (d : R P (X :: Γ) m T) : ∃ U, Red (T.inst a) U ∧ R P Γ (m.inst a) U := by
  rcases v with ⟨_, h, c, y⟩|u
  · exact DependentRead.replace w h ((Conv.red r).symm.trans c) y d
  exact u.replace w r d

theorem Accept.bare (w : Family P e B) (b : Bare B) (c : Conv A B)
    (x : R P Γ a T) (j : Conv T A) : Accept P e Γ a A :=
  .inl ⟨_, w, c, .reduce rfl x (b.down (j.trans c))⟩

theorem missed (w : Fresh P e) (h : VisibleArgument.Obstruction P Γ a A b) :
    ¬ Accept P e Γ a A := by
  intro v
  obtain ⟨_, _, _, _, _, l, _, _, _, _, y, bad⟩ := h
  obtain ⟨_, _, t⟩ := v.replace w l y
  exact bad ⟨_, .refl, _, t⟩

theorem mixed (w : Fresh P e) (z : Tel P Z) (d : Supply P Z Γ σ) (x : R P Z E (sort e))
    (v : ∀ {i T}, Lookup Z i T → Accept P e Γ (σ i) (T.sub σ)) :
    SomeSort P Γ (E.sub σ) := by
  apply Classical.byContradiction
  intro k
  obtain ⟨_, _, _, _, p, _, _, _, h⟩ := VisibleArgument.specialize w.base z x d (SingleChange.lost k)
  exact missed w h (v p.lookup)

end FrontierResearch.DependentRead
