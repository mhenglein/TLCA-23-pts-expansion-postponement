import NeutralLoop
import NeutralBoundary

/-! Three equivalent formulations of the six-round condition. -/
namespace FrontierResearch.NeutralReflect
open Tm Regular
open ExtraArgument.Fixed (NF NonLam Passive)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B C X Y T U V m b n f a : Tm S} {i j : Nat} {s t : S}
  {σ τ : Nat → Tm S} {ρ κ : Nat → Nat}

open NormalTelescope (Rules Tel Supply ClosedSpecializes)
open SingleChange (SomeSort)
open TwoActual (Six)
variable {e : S} {lo : Nat}

/-- All applications built from normal leaves. The leaves can be open. -/
inductive Tree : Tm S → Prop where
  | nf {m : Tm S} : NF m → Tree m
  | app {f a : Tm S} : Tree f → Tree a → Tree (app f a)

theorem treeMatch (r : Rules P e) (test : ClosedSpecializes P e) (c : Covered P Γ)
    (h : Tree m) (d : D P Γ m T) : ∃ U, R P Γ m U ∧ Conv U T := by
  induction h generalizing T with
  | nf n => exact (c.answer r test n d).matched
  | app _ _ left right =>
    cases Uniqueness.view d with
    | app x y l =>
      obtain ⟨_, g, i⟩ := left x
      obtain ⟨_, a, j⟩ := right y
      obtain ⟨_, p, q⟩ := i.join
      obtain ⟨_, _, rfl, u, b⟩ := q.pi_inv
      have t := NormalTelescope.applyConv (.reduce rfl g p) a (j.trans (.red u))
      exact ⟨_, t, (Conv.red (b.sub (Tm.single _))).symm.trans l⟩

theorem treeExact (r : Rules P e) (test : ClosedSpecializes P e) (b : Built P Γ)
    (h : Tree m) (n : NF T) (d : D P Γ m T) : R P Γ m T := by
  obtain ⟨_, x, k⟩ := treeMatch r test (b.covered r test) h d
  exact .reduce rfl x (n.down k)

/-- Only a syntactic condition on the declarations. -/
inductive Near : List (Tm S) → Prop where
  | nil : Near []
  | cons {A Γ : _} : Near Γ → Shallow A → Near (A :: Γ)

theorem buildNear (r : Rules P e) (test : ClosedSpecializes P e)
    (h : Near Γ) (v : Valid P .ordinary Γ) : Built P Γ := by
  induction h with
  | nil => exact .nil
  | cons _ a i =>
    obtain ⟨_, y⟩ := PrincipalSupply.previous (v.vars .zero)
    have b := i (valid y)
    obtain ⟨x, g⟩ := shallow r test (b.covered r test) a y
    exact .cons b x g

def OnBuilt (P : Spec S) :=
  ∀ {Γ m T}, Built P Γ → Tree m → NF T → D P Γ m T → R P Γ m T

def OnNear (P : Spec S) :=
  ∀ {Γ m T}, Near Γ → Tree m → NF T → D P Γ m T → R P Γ m T

def OpenSpecializes (P : Spec S) :=
  ∀ {Γ Z E s σ}, Built P Γ → Tel P Z → R P Z E (sort s) → NF E → Supply P Z Γ σ →
    SomeSort P Γ (E.sub σ)

theorem onBuilt (r : Rules P e) (lo : Nat) : Six P e lo ↔ OnBuilt P := by
  constructor
  · intro s Γ m T b h n d
    exact treeExact r ((TwoActual.sixth r lo).mpr s) b h n d
  · intro h
    apply (PrincipalSupply.closedSort r lo).mpr
    intro m n d
    exact h .nil (.nf n) .sort d

theorem onNear (r : Rules P e) (lo : Nat) : Six P e lo ↔ OnNear P := by
  constructor
  · intro s Γ m T b h n d
    have test : ClosedSpecializes P e := (TwoActual.sixth r lo).mpr s
    exact treeExact r test (buildNear r test b (valid d)) h n d
  · intro h
    apply (PrincipalSupply.closedSort r lo).mpr
    intro m n d
    exact h .nil (.nf n) .sort d

theorem onOpen (r : Rules P e) (lo : Nat) : Six P e lo ↔ OpenSpecializes P := by
  rw [← TwoActual.sixth r lo]
  constructor
  · intro h Γ Z E s σ b z x n a
    exact (b.covered r h).specializes r h z x n a
  · intro h Z E σ z x n a
    exact h .nil z x n a

end FrontierResearch.NeutralReflect
