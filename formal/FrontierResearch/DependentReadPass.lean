import FrontierResearch.DependentReadChain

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

/-- Require one comparison after any substitution and any reduction
    of the annotation. The quantifier includes arbitrary raw images. -/
def Allows (P : Spec S) (e : S) (A : Tm S) :=
  ∀ {Γ σ X V a}, Red (A.sub σ) X → R P Γ a V → Conv V X → Output P e Γ a X

theorem Allows.sub (h : Allows P e A) (σ : Nat → Tm S) : Allows P e (A.sub σ) := by
  intro Γ τ X V a r
  rw [sub_sub] at r
  exact h r

theorem Allows.ren (h : Allows P e A) (ρ : Nat → Nat) : Allows P e (A.ren ρ) := by
  rw [ren_as_sub]
  exact h.sub _

theorem Allows.red (h : Allows P e A) (r : Red A B) : Allows P e B :=
  fun {_ σ _ _ _} u => h ((r.sub σ).trans u)

theorem familyAllows (w : Fresh P e) (v : Family P e B)
    (n : NF B) (c : Conv A B) : Allows P e A := by
  intro Γ σ X V a r y k
  have g := convSub c σ
  rw [closed (formed w v)] at g
  have h := (Conv.red r).symm.trans g
  exact ⟨_, start v h (valid y), .reduce rfl y (n.down (k.trans h))⟩

theorem fixedAllows (P : Spec S) (e : S) (v : ∀ σ, NF (A.sub σ)) :
    Allows P e A := by
  intro Γ σ X V a r y k
  cases (v σ).frozen r
  exact ⟨_, .same, .reduce rfl y ((v σ).down k)⟩

inductive Pass (P : Spec S) (e : S) : Tm S → Tm S → Prop
  | var {n} : Pass P e (.var n) (.var n)
  | sort {s} : Pass P e (.sort s) (.sort s)
  | app {f g a b} : Pass P e f g → Pass P e a b → Pass P e (.app f a) (.app g b)
  | lam {A C b d} : Pass P e A C → Pass P e b d → Pass P e (.lam A b) (.lam C d)
  | pi {A C B D} : Pass P e A C → Pass P e B D → Pass P e (.pi A B) (.pi C D)
  | beta {A b d a c : Tm S} : Allows P e A → Pass P e b d → Pass P e a c → Pass P e (.app (.lam A b) a) (d.inst c)

theorem Pass.id (a : Tm S) : Pass P e a a := by
  induction a with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j

theorem Pass.red (h : Pass P e a b) : Red a b := by
  induction h with
  | var | sort => exact .refl
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j
  | beta _ _ _ i j => exact .trans (.app (.lam .refl i) j) .beta

theorem Pass.ren (h : Pass P e a b) (ρ : Nat → Nat) : Pass P e (a.ren ρ) (b.ren ρ) := by
  induction h generalizing ρ with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app (i _) (j _)
  | lam _ _ i j => exact .lam (i _) (j _)
  | pi _ _ i j => exact .pi (i _) (j _)
  | beta g _ _ i j => rw [ren_inst]; exact .beta (g.ren _) (i _) (j _)

theorem Pass.sub (h : Pass P e a b) {σ τ : Nat → Tm S} (r : ∀ n, Pass P e (σ n) (τ n)) :
    Pass P e (a.sub σ) (b.sub τ) := by
  have up : ∀ {σ τ : Nat → Tm S}, (∀ n, Pass P e (σ n) (τ n)) →
      ∀ n, Pass P e (lift σ n) (lift τ n) := by
    intro σ τ g n; cases n with
    | zero => exact .var
    | succ n => exact (g n).ren _
  induction h generalizing σ τ with
  | var => exact r _
  | sort => exact .sort
  | app _ _ i j => exact .app (i r) (j r)
  | lam _ _ i j => exact .lam (i r) (j (up r))
  | pi _ _ i j => exact .pi (i r) (j (up r))
  | beta g _ _ i j => rw [sub_inst]; exact .beta (g.sub _) (i (up r)) (j r)

theorem Pass.inst {d : Tm S} (h : Pass P e a b) (g : Pass P e c d) :
    Pass P e (a.inst c) (b.inst d) := by
  apply h.sub (σ := single c) (τ := single d)
  intro n; cases n with
  | zero => exact g
  | succ => exact .var



end FrontierResearch.DependentRead
