import FrontierResearch.DomainDescentCheck

namespace FrontierResearch.InteriorSupply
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
open DependentRead (maps Trace Steps Images Output substitute Family Allows Event Pass)
open ResidualCall (Source From Mark Site Returns Failure Block Fits Answer Round Change First Through LateFailures Hit Actual)
open HeadFrame (mass)
open NormalTelescope (abs seven sevenNF closeAbs)
open ActualIdentity (Cut copy applyLast old)
open HeadCall (Recover)
open VisibleArgument (Position Suffix Obstruction)
open NormalTelescope (skip finish Blocks wrap)
open ActualIdentity (body hvar uvar useAt)
open DomainDescent (slot Original Located Split)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ Ξ₁ Ξ₂ : List (Tm S)} {e p q s t o : S}
  {A B C L X Y T U V W I E F G M N D₀ J K O R₀ : Tm S}
  {p₀ u v a b c d f g h m n r w x y z : Tm S} {args rest : List (Tm S)}
  {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat} {i j k l lo : Nat} {H H₁ H₂ H₃ : Source S} {F₀ G₀ : Tm S → Prop} {K₀ L₀ : Tm S → Tm S}

/-- The declaration and the normal application used at a position
    of the C096 route. -/
def side (Z : List (Tm S)) (E m : Tm S) := arr (prod Z E) (prod Z m)

def probe (e : S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) :=
  wrap e (useAt Z Γ σ (hvar Γ))

theorem principal (r : Rules P e) (z : Tel P Z) (y : R P Z E (sort e))
    (x : R P Z m (sort e))
    (u : R P (Γ ++ [prod Z E, side Z E m]) (useAt Z Γ σ (hvar Γ)) T) :
    Red (m.sub σ) T := by
  have p := closeProd r z x
  have a := SingleChange.arrow r (closeProd r z y) p
  refine SingleChange.feeds Z σ ?_ u
  intro X g
  rw [closed p]
  obtain ⟨_, _, f, _, t⟩ := Pair.appInv g
  obtain ⟨_, _, eq, _, v⟩ := (Pair.varInv f (SingleChange.entry a Γ _)).pi_inv
  cases eq
  have j := v.sub (Tm.single (uvar Γ))
  rw [← inst, inst_ren_succ] at j
  exact j.trans t

theorem typeAt (r : Rules P e) (z : Tel P Z) (y : R P Z E (sort e))
    (x : R P Z m (sort e)) (d : Supply P Z Γ σ) :
    R P (Γ ++ [prod Z E, side Z E m]) (useAt Z Γ σ (hvar Γ)) (m.sub σ) := by
  have p := closeProd r z x
  have a := closeProd r z y
  have w := ActualIdentity.supplyLonger d (SingleChange.pairValid r a p)
  have g := w.valid.vars (SingleChange.entry (SingleChange.arrow r a p) Γ (prod Z E))
  have j := Has.app g (w.valid.vars (ActualIdentity.uLookup a Γ _))
  rw [inst_ren_succ] at j
  exact w.use p j

theorem probeAt (r : Rules P e) (z : Tel P Z) (y : R P Z E (sort e))
    (x : R P Z m (sort e)) (d : Supply P Z Γ σ) (j : Red (copy Z E) m) :
    Recover P (Γ ++ [prod Z E, side Z E m]) (probe e Z Γ σ) ↔ SomeSort P Γ (m.sub σ) := by
  constructor
  · intro g
    obtain ⟨_, _, _, t, u, v⟩ := ContextForce.sortedBody r.ax g
    have n := d.normal (f := app (hvar Γ) (uvar Γ)) (.app .var .var
      (by intro _ _ h; cases h)) (by intro _ _ h; cases h)
    cases n.1.frozen t
    exact SingleChange.dropOlder r (ActualIdentity.instanceSorted r z y d) (j.sub σ)
      ⟨_, _, principal r z y x u, v⟩
  · rintro ⟨_, _, k, g⟩
    have u := Has.reduce rfl (typeAt r z y x d) k
    have t := SingleChange.longer (valid u) g
    exact ⟨_, .refl, _, .abs (.wk u ((valid u).sorts r.ax)) (NormalTelescope.dummySort r t)⟩

end FrontierResearch.InteriorSupply
