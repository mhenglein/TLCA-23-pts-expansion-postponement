import FrontierResearch.NormalTelescopeControl

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalReturn (arr arrRen)
open SortWitness (NoPi)

/-- The index bounds nesting on the input side. Outputs of arrows
    are independent, and leaves need not be literal sorts. -/
inductive Simple : Nat → Tm S → Prop where
  | leaf {i : Nat} {X : Tm S} : NF X → NoPi X → Simple i X
  | arrow {i : Nat} {A B : Tm S} : Simple i A → Simple (i+1) B → Simple (i+1) (arr A B)

theorem Simple.nf (h : Simple i X) : NF X := by
  induction h with
  | leaf n _ => exact n
  | arrow _ _ x y => exact .pi x (y.ren _)

theorem Simple.ren (h : Simple i X) (ρ : Nat → Nat) : Simple i (X.ren ρ) := by
  induction h with
  | leaf n p => exact .leaf (n.ren _) (NormalReturn.noPiRen n p ρ)
  | arrow _ _ x y => rw [arrRen]; exact .arrow x y

theorem Simple.arrowParts (h : Simple (i+1) (pi A B)) :
    Simple i A ∧ ∃ X, B = sh X ∧ Simple (i+1) X := by
  cases h with
  | leaf _ p => exact (p .refl).elim
  | arrow a b => exact ⟨a, _, rfl, b⟩

theorem Simple.base (h : Simple 0 X) : NoPi X := by
  cases h with | leaf _ p => exact p

/-- Whole assignment or a suffix of its nondependent arrows. -/
inductive Suffix : Tm S → Tm S → Prop where
  | self {X : Tm S} : Suffix X X
  | next {X A B : Tm S} : Suffix X (arr A B) → Suffix X B

theorem Suffix.sub (h : Suffix X Y) (σ : Nat → Tm S) : Suffix (X.sub σ) (Y.sub σ) := by
  induction h with
  | self => exact .self
  | next _ i => rw [NormalTelescope.arrSub] at i; exact .next i

theorem Suffix.simple (h : Suffix X Y) (v : Simple i X) : Simple i Y := by
  induction h with
  | self => exact v
  | @next A B _ a =>
    cases i with
    | zero => exact (a.base .refl).elim
    | succ i =>
      obtain ⟨_, Y, h, b⟩ := a.arrowParts
      have eq := congrArg (fun t : Tm S => t.ren Nat.pred) h
      unfold sh at eq
      rw [Thin.lower, Thin.lower] at eq
      rwa [eq]

theorem Suffix.sorted (h : Suffix X Y) (v : R P Γ X (sort s)) :
    ∃ t, R P Γ Y (sort t) := by
  induction h with
  | self => exact ⟨_, v⟩
  | @next A B _ a =>
    obtain ⟨_, g⟩ := a
    obtain ⟨p, b⟩ := codomain g
    have j := Thin.drop (valid g) b (m := B) .refl
    rw [Thin.lower] at j
    exact ⟨_, j⟩

/-- When the tail changes at a declaration, its new value is
    independent of any subsequently introduced binders. -/
inductive Link : Tm S → Tm S → Tm S → Prop where
  | same {X T : Tm S} : Link X T T
  | atEnd {X T U : Tm S} : Suffix X U → Conv T U → Link X T U
  | cod {X A T U : Tm S} : Link (sh X) T U → Link X (pi A T) (pi A U)

theorem Link.conv (h : Link X T U) : Conv T U := by
  induction h with
  | same => exact .red .refl
  | atEnd _ c => exact c
  | cod _ a => exact Uniqueness.piCod _ a

theorem Link.sub (h : Link X T U) (σ : Nat → Tm S) :
    Link (X.sub σ) (T.sub σ) (U.sub σ) := by
  induction h generalizing σ with
  | same => exact .same
  | atEnd k c => exact .atEnd (k.sub _) (convSub c _)
  | cod _ a =>
    have w := a (lift σ)
    unfold sh at w
    rw [sub_ren_succ] at w
    exact .cod w

theorem Link.up (h : Link X T U) : Link (sh X) (sh T) (sh U) := by
  unfold sh
  rw [ren_as_sub, ren_as_sub, ren_as_sub]
  exact h.sub _

theorem Link.inst (h : Link (sh X) T U) (a : Tm S) : Link X (T.inst a) (U.inst a) := by
  have x := h.sub (single a)
  rwa [← Tm.inst, inst_ren_succ] at x

theorem Link.project (h : Link X T U) (r : Red T Y) : ∃ V, Link X Y V ∧ Red U V := by
  induction h generalizing Y with
  | same => exact ⟨_, .same, r⟩
  | atEnd k c => exact ⟨_, .atEnd k ((Conv.red r).symm.trans c), .refl⟩
  | cod _ a =>
    obtain ⟨_, _, rfl, l, b⟩ := r.pi_inv
    obtain ⟨_, p, q⟩ := a b
    exact ⟨_, .cod p, .pi l q⟩

end FrontierResearch.SupplyReturn
