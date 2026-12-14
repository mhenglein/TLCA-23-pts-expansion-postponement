import FrontierResearch.DependentDomainFrontier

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

open SupplyReturn (layerDev)
open Uniqueness (Functional)

/-- A target assignment accessible by finite replacements from T.
    The test does not demand that the final assignment is normal. -/
def Fit (P : Spec S) (Γ : List (Tm S)) (a T : Tm S) :=
  Output P (endpoints P Γ) Γ a T

theorem exactFit (y : R P Γ a T) : Fit P Γ a T := ⟨_, .refl, y⟩

theorem Fit.project (h : Fit P Γ a T) (r : Red T U) : Fit P Γ a U := by
  obtain ⟨_, q, k⟩ := h
  obtain ⟨_, j, t⟩ := q.project (range P Γ) r
  exact ⟨_, j, .reduce rfl k t⟩

theorem ofEndpoint (x : R P Γ a Y) (c : Conv Y T) (e : endpoints P Γ Y) :
    Fit P Γ a T := ⟨_, .one (.stop e c.symm), x⟩

theorem rightEndpoint (g : Right X) (x : R P Γ X (sort s)) : endpoints P Γ X := by
  induction g generalizing s with
  | leaf n p => exact add (.typ (.normal n) (.inl p) x)
  | arrow a b i =>
    obtain ⟨_, y⟩ := Suffix.sorted (.next .self) x
    exact add (.typ (.normal (.pi a (b.nf.ren _))) (.inr ⟨_, _, .refl, i y⟩) x)

theorem ofClear (y : R P Γ a Y) (c : Conv Y T) (w : Clear P Γ T) : Fit P Γ a T := by
  obtain ⟨_, l, r⟩ := c.join
  obtain ⟨_, u, v⟩ := (w.red r).ready
  exact ofEndpoint (.reduce rfl y (l.trans u)) (.symm (.red (r.trans u))) v

theorem fault (y : R P Γ a Y) (c : Conv Y T) (n : ¬ Fit P Γ a T) :
    Barrier T ∨ Shortage P Γ T := by
  exact Classical.or_iff_not_imp_left.mpr fun p => Classical.byContradiction fun h =>
    n (ofClear y c ⟨p, h⟩)

theorem functionalFault (f : Functional P) (y : R P Γ a Y) (c : Conv Y T)
    (n : ¬ Fit P Γ a T) :
    Barrier T ∨ ∃ i, ClosedReturn.Lost P Γ (Delay.advance i T) := by
  rcases fault y c n with b | h
  · exact .inl b
  · exact .inr (ClosedReturn.escape (h.loss (valid y) f))

def Covered (P : Spec S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) :=
  ∀ {i T}, Lookup Z i T → Fit P Γ (σ i) (dev (T.sub σ))

theorem includes (h : SupplyReturn.Covered P Z Γ σ) : Covered P Z Γ σ := by
  intro i T d
  rcases h d with u | ⟨_, _, c, r, x, y⟩
  · exact exactFit u
  · exact ofEndpoint y (c.symm.trans (.red (Par.id _).triangle.red)) (rightEndpoint r x)

theorem after (z : Tel P Z) (d : Supply P Z Γ σ) (h : Covered P Z Γ σ)
    (x : R P Z m T) (n : NF m) : ∃ U, R P Γ (dev (m.sub σ)) U ∧ (∀ s, T = sort s → U = sort s) := by
  let τ := fun j => if j < Z.length then σ j else var j
  have same : ∀ i, i < Z.length → σ i = τ i := by intro i l; simp only [τ, if_pos l]
  have v : ∀ j, NF (τ j) := by
    intro j
    unfold τ
    split
    · exact d.nf _ ‹_›
    · exact .var
  have g : Images P true (endpoints P Γ) Z Γ τ := by
    refine ⟨d.valid, fun _ => v, range _ _, ?_⟩
    intro i U l
    obtain ⟨_, y⟩ := FailedReturn.assigned z.valid l
    rw [act, ← same i (RequestSupport.lookup l (Nat.le_refl _)).1, layerDev v (z.normalLookup l),
      ← NormalTelescope.scope y _ _ same]
    exact h l
  rw [NormalTelescope.scope x _ _ same, ← layerDev v n]
  obtain ⟨_, r, k⟩ := (developed x g).finish
  exact ⟨_, k, fun s eq => by subst T; exact r.fromSort⟩

theorem keptSort (z : Tel P Z) (d : Supply P Z Γ σ) (h : Covered P Z Γ σ)
    (x : R P Z m (sort s)) (n : NF m) : R P Γ (dev (m.sub σ)) (sort s) := by
  obtain ⟨_, y, l⟩ := after z d h x n
  rwa [l _ rfl] at y


end FrontierResearch.DependentDomain
