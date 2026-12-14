import FrontierResearch.DependentDomainProject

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

open Spines (Stuck)
open Uniqueness (Functional piParts)

/-- No well-foundedness condition. The arrow obtained here need not
    have an R sorting. The tail remains in the same family. -/
def Next (F : Tm S → Prop) (X : Tm S) : Prop :=
  NoPi X ∨ ∃ D U, Red X (arr D U) ∧ F U

theorem upNP (v : NoPi X) : NoPi (sh X) := by
  intro A B r
  have z := r.ren Nat.pred
  rw [Thin.lower] at z
  exact v z

theorem Next.up (v : Next F X) : Next (Raised F) (sh X) := by
  rcases v with h | ⟨_, _, r, t⟩
  · exact .inl (upNP h)
  · have y := r.ren Nat.succ
    rw [NormalReturn.arrRen] at y
    exact .inr ⟨_, _, y, _, t, rfl⟩

def Determined (P : Spec S) (Y : Tm S) :=
  Functional P ∨ (NoPi Y ∧ NoSort Y)

theorem Determined.up (p : Determined P Y) : Determined P (sh Y) := by
  rcases p with f | ⟨v,t⟩
  · exact .inl f
  · refine .inr ⟨upNP v, ?_⟩
    intro _ r
    have z := r.ren Nat.pred
    rw [Thin.lower] at z
    exact t z

theorem Determined.unique (p : Determined P Y) (x : D P Γ m Y) (y : D P Γ m T) : Conv Y T := by
  rcases p with f | ⟨u,v⟩
  · exact Uniqueness.unique f x y
  · exact SortWitness.uniqueAt u v x y

inductive Entry (P : Spec S) (Γ : List (Tm S)) (F : Tm S → Prop) : Tm S → Prop where
  | typ {X : Tm S} {s : S} : Firm P X → Next F X → R P Γ X (sort s) → Entry P Γ F X
  | obj {X Y : Tm S} : F Y → NoPi X → Stuck X → Determined P Y → R P Γ X Y → Entry P Γ F X

def RangeOk (P : Spec S) (Γ : List (Tm S)) (F : Tm S → Prop) :=
  ∀ {X}, F X → Entry P Γ F X

theorem RangeOk.up (w : RangeOk P Γ F) (x : R P Γ A (sort s)) :
    RangeOk P (A :: Γ) (Raised F) := by
  rintro _ ⟨_, u, rfl⟩
  cases w u with
  | typ g d y => exact .typ (g.ren (ψ := Nat.pred) (fun _ => rfl)) d.up (.wk y x)
  | obj f v z t y =>
    refine .obj ⟨_, f, rfl⟩ (upNP v) ?_ t.up (.wk y x)
    intro _ _ r
    have k := r.ren Nat.pred
    rw [Thin.lower] at k
    exact z k

theorem objectNP (q : NoSort Y) (y : R P Γ X Y) : NoPi X := by
  intro A B r
  cases Uniqueness.view (Subject.reduction (Subject.sound y) r) with
  | prod _ _ _ c => exact q (NF.sort.down c.symm)

theorem objectStuck (q : NoPi Y) (y : R P Γ X Y) : Stuck X := by
  intro A b r
  cases Uniqueness.view (Subject.reduction (Subject.sound y) r) with
  | abs _ _ c => exact SortWitness.transferPi q c.symm .refl

theorem RangeOk.rigid (w : RangeOk P Γ F) : Rigid F := by
  intro X f
  cases w f with
  | typ _ _ y => exact objectStuck (fun r => by cases Red.fromSort r) y
  | obj _ _ p _ _ => exact p

theorem Entry.map (u : Entry P Γ F X) (p : ∀ Y, F Y → G Y) : Entry P Γ G X := by
  cases u with
  | typ g w y =>
    refine .typ g ?_ y
    rcases w with v | ⟨_, _, d, a⟩
    · exact .inl v
    · exact .inr ⟨_, _, d, p _ a⟩
  | obj f v z t y => exact .obj (p _ f) v z t y

def endpoints (P : Spec S) (Γ : List (Tm S)) (X : Tm S) :=
  ∃ F, RangeOk P Γ F ∧ F X

theorem range (P : Spec S) (Γ : List (Tm S)) : RangeOk P Γ (endpoints P Γ) := by
  rintro X ⟨F, w, x⟩
  exact (w x).map (fun _ y => ⟨_, w, y⟩)

theorem add (w : Entry P Γ (endpoints P Γ) X) : endpoints P Γ X := by
  let F := fun T => endpoints P Γ T ∨ X = T
  have p : ∀ Y, endpoints P Γ Y → F Y := fun _ h => .inl h
  refine ⟨F, ?_, .inr rfl⟩
  rintro T (h | rfl)
  · exact ((range P Γ) h).map p
  · exact w.map p

theorem expose (w : RangeOk P Γ F) (v : Patch F (pi A B) U) (j : Patch F a b) :
    ∃ D C, Red U (pi D C) ∧ Conv A D ∧ Patch F (B.inst a) (C.inst b) := by
  cases v with
  | pi l u => exact ⟨_, _, .refl, l.conv, u.plug j⟩
  | literal r => obtain ⟨_, _, e, _⟩ := r.pi_inv; cases e
  | stop z c =>
    cases w z with
    | obj _ p _ _ _ => exact (SortWitness.transferPi p c.symm .refl).elim
    | typ _ k _ =>
      rcases k with p | ⟨D, Y, r, g⟩
      · exact (SortWitness.transferPi p c.symm .refl).elim
      obtain ⟨l, h⟩ := piParts (c.trans (.red r))
      have q := convSub h (Tm.single a)
      rw [← Tm.inst, ← Tm.inst, inst_ren_succ] at q
      refine ⟨_, _, r, l, ?_⟩
      rw [inst_ren_succ]
      exact .stop g q

theorem Patch.apply (w : RangeOk P Γ F) (v : Patch F (Tm.pi A B) U)
    (x : R P Γ f U) (j : Patch F a b) (y : R P Γ b Y) (c : Conv Y A) :
    ∃ V, Patch F (B.inst a) V ∧ R P Γ (Tm.app f b) V := by
  obtain ⟨_, _, r, l, p⟩ := expose w v j
  exact ⟨_, p, NormalTelescope.applyConv (.reduce rfl x r) y (c.trans l)⟩


end FrontierResearch.DependentDomain
