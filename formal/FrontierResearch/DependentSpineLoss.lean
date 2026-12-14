import FrontierResearch.DependentSpine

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

variable {D₀ C₀ : Tm S}

/-- Any domain admitting the C093 substitution argument can be tried
    when sorting the generic codomain. No sort premise on that domain. -/
theorem Miss.generic (v : Miss P Γ f a A B) (x : R P Γ f (pi D₀ C))
    (c : Conv (pi A B) (pi D₀ C)) (y : Fit P Γ a Y) (h : Conv A Y) :
    Lost P (Y :: Γ) C := by
  intro V r q t
  obtain ⟨_, w, j⟩ := y
  obtain ⟨_, u, g⟩ := (DependentDomain.replace (DependentDomain.range _ _) w j t).finish
  rw [u.fromSort] at g
  obtain ⟨l, k⟩ := piParts c
  have m := NormalTelescope.applyConv (.reduce rfl x (.pi .refl r)) j
    (w.conv.symm.trans (h.symm.trans l))
  exact v.bad ⟨_, m, convSub (k.trans (.red r)) (single a), .inr ⟨_, g⟩⟩

theorem Miss.concrete (v : Miss P Γ f a A B) (x : R P Γ f (pi D₀ C))
    (c : Conv (pi A B) (pi D₀ C)) : Lost P Γ (C.inst a) := by
  obtain ⟨_, _, y, h, _⟩ := v.both.2
  obtain ⟨l, k⟩ := piParts c
  have m := NormalTelescope.applyConv x y (h.symm.trans l)
  intro V r q t
  exact v.bad ⟨_, .reduce rfl m r, (convSub k (single a)).trans (.red r), .inr ⟨_, t⟩⟩

/-- At every product aligned with an actual argument assignment, the
    loss is already permanent at the product itself. -/
theorem Miss.matched (v : Miss P Γ f a A B) (x : R P Γ f (pi D₀ C))
    (c : Conv (pi A B) (pi D₀ C)) (y : R P Γ a D₀) : Lost P Γ (pi D₀ C) := by
  intro V r q t
  obtain ⟨_, _, rfl, l, k⟩ := r.pi_inv
  obtain ⟨_, z⟩ := codomain t
  exact v.concrete x c (k.sub (single a)) _ (instantiate z (.reduce rfl y l))

theorem Miss.notCofinal (v : Miss P Γ f a A B) (x : R P Γ f X)
    (c : Conv (pi A B) X) : ¬ Cofinal P Γ X := by
  obtain ⟨_, k, l⟩ := c.join
  obtain ⟨_, _, rfl, u, _⟩ := k.pi_inv
  obtain ⟨_, _, y, h, _⟩ := v.both.2
  obtain ⟨_, d, g⟩ := (h.symm.trans (.red u)).join
  have e := l.trans (.pi g .refl)
  intro w
  obtain ⟨_, _, z, t⟩ := w e
  exact v.matched (.reduce rfl x e) (c.trans (.red e)) (.reduce rfl y d) z _ t

theorem Miss.incompatible (v : Miss P Γ f a A B) (x : R P Γ f (pi D₀ C))
    (c : Conv (pi A B) (pi D₀ C)) (t : R P Γ (pi D₀ C) (sort s)) :
    (¬ Fit P Γ a D₀) ∧ Apart P Γ a D₀ ∧ ¬ NF D₀ ∧ (∃ L E, Red D₀ (pi L E)) ∧
    (DependentDomain.Barrier D₀ ∨ DependentDomain.Shortage P Γ D₀) := by
  obtain ⟨_, z⟩ := codomain t
  have k := (piParts c).1
  have no : ¬ Fit P Γ a D₀ := fun g => v.generic x c g k .refl _ z
  obtain ⟨Y, _, y, h, m⟩ := v.both.2
  have w := h.symm.trans k
  refine ⟨no, DependentDomain.apart no, fun n => no (DependentDomain.exactFit
    (.reduce rfl y (n.down w))), ?_, DependentDomain.fault y w no⟩
  apply Classical.byContradiction
  intro bad
  apply no
  apply DependentDomain.neutralFit y m w
  intro L E r
  obtain ⟨_, d, e⟩ := (w.symm.trans (.red r)).join
  obtain ⟨_, _, rfl, _⟩ := e.pi_inv
  exact bad ⟨_, _, d⟩


theorem under (d : D P (D₀ :: Γ) C (sort s)) (x : D P Γ D₀ (sort t))
    (y : R P Γ Y (sort p)) (h : Conv D₀ Y) : D P (Y :: Γ) C (sort s) := by
  have z := Subject.sound y
  have m : MapTo P .ordinary (D₀ :: Γ) (Y :: Γ) var := by
    refine ⟨(valid z).extend z, ?_⟩
    intro i V k
    rw [sub_id]
    cases k with
    | zero => exact .conv rfl (.start z) (.wk x z) (Spines.convRen h.symm _)
    | succ l => exact .wk ((valid z).vars l) z
  have u := transport d m
  rwa [sub_id] at u

theorem Miss.fresh (v : Miss P Γ f a A B) (x : R P Γ f (pi D₀ C))
    (c : Conv (pi A B) (pi D₀ C)) (y : R P Γ a Y) (h : Conv A Y)
    (t : R P Γ Y (sort s)) :
    (∃ p, D P (Y :: Γ) C (sort p)) ∧ Lost P (Y :: Γ) C := by
  obtain ⟨_, u⟩ := sortProduct (Subject.sound x)
  obtain ⟨_, z⟩ := codomain u
  obtain ⟨_, m⟩ := domain u
  exact ⟨⟨_, under z m t ((piParts c).1.symm.trans h)⟩,
    v.generic x c (DependentDomain.exactFit y) h⟩

end FrontierResearch.DependentSpine
