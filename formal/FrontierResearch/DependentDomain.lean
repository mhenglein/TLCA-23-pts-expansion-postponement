import FrontierResearch.ClosedReturnLong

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

/-- Fixed replacements can be used at disjoint positions in arbitrary
    syntax. Under a binder only their weakenings are available. -/
inductive Patch : (Tm S → Prop) → Tm S → Tm S → Prop where
  | var {F : Tm S → Prop} {i : Nat} : Patch F (var i) (var i)
  | sort {F : Tm S → Prop} {p : S} : Patch F (sort p) (sort p)
  | pi {F : Tm S → Prop} {A B X Y : Tm S} :
      Patch F A X → Patch (Raised F) B Y → Patch F (pi A B) (pi X Y)
  | lam {F : Tm S → Prop} {A b X c : Tm S} :
      Patch F A X → Patch (Raised F) b c → Patch F (lam A b) (lam X c)
  | app {F : Tm S → Prop} {f a g b : Tm S} :
      Patch F f g → Patch F a b → Patch F (app f a) (app g b)
  | literal {F : Tm S → Prop} {T : Tm S} {s : S} :
      Red T (sort s) → Patch F T (sort s)
  | stop {F : Tm S → Prop} {T U : Tm S} :
      F U → Conv T U → Patch F T U

theorem Patch.same (T : Tm S) : Patch F T T := by
  induction T generalizing F with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j

theorem Patch.conv (u : Patch F T U) : Conv T U := by
  induction u with
  | var | sort => exact .red .refl
  | stop _ v => exact v
  | literal r => exact .red r
  | pi _ _ i j | lam _ _ i j | app _ _ i j =>
    obtain ⟨_, l, m⟩ := i.join
    obtain ⟨_, p, q⟩ := j.join
    first
    | exact (Conv.red (.pi l p)).trans (.symm (.red (.pi m q)))
    | exact (Conv.red (.lam l p)).trans (.symm (.red (.lam m q)))
    | exact (Conv.red (.app l p)).trans (.symm (.red (.app m q)))

theorem raisedRen (p : ∀ X, F X → G (X.ren ρ)) :
    ∀ Y, Raised F Y → Raised G (Y.ren (under ρ)) := by
  rintro Y ⟨X, h, rfl⟩
  exact ⟨_, p X h, by unfold sh; rw [ren_ren, ren_ren]; rfl⟩

theorem Patch.ren (u : Patch F T U) (p : ∀ X, F X → G (X.ren ρ)) :
    Patch G (T.ren ρ) (U.ren ρ) := by
  induction u generalizing G ρ with
  | var => exact .var
  | sort => exact .sort
  | literal r => exact .literal (r.ren _)
  | stop a c => exact .stop (p _ a) (Spines.convRen c _)
  | app _ _ i j => exact .app (i p) (j p)
  | pi _ _ i j => exact .pi (i p) (j (raisedRen p))
  | lam _ _ i j => exact .lam (i p) (j (raisedRen p))

theorem Patch.up (u : Patch F T U) : Patch (Raised F) (sh T) (sh U) :=
  u.ren (fun _ h => ⟨_, h, rfl⟩)

theorem raisedMap (p : ∀ X, F X → G (X.sub σ)) :
    ∀ Y, Raised F Y → Raised G (Y.sub (lift σ)) := by
  rintro Y ⟨X, h, rfl⟩
  exact ⟨_, p X h, sub_ren_succ _ _⟩

theorem Patch.sub (u : Patch F T U) (p : ∀ X, F X → G (X.sub σ))
    (v : ∀ i, Patch G (σ i) (τ i)) (q : ∀ X, F X → X.sub σ = X.sub τ) :
    Patch G (T.sub σ) (U.sub τ) := by
  have up : ∀ {σ τ : Nat → Tm S} {G}, (∀ i, Patch G (σ i) (τ i)) →
      ∀ i, Patch (Raised G) (lift σ i) (lift τ i) := by
    intro σ τ G z i
    cases i with
    | zero => exact .var
    | succ j => exact (z j).up
  have eq : ∀ {σ τ : Nat → Tm S} {F : Tm S → Prop}, (∀ X, F X → X.sub σ = X.sub τ) →
      ∀ X, Raised F X → X.sub (lift σ) = X.sub (lift τ) := by
    rintro σ τ F z X ⟨_, y, rfl⟩
    unfold sh
    rw [sub_ren_succ, sub_ren_succ, z _ y]
  induction u generalizing G σ τ with
  | var => exact v _
  | sort => exact .sort
  | literal r => exact .literal (r.sub _)
  | stop a c =>
    have h := convSub c σ
    rw [← q _ a]
    exact .stop (p _ a) h
  | app _ _ i j => exact .app (i p v q) (j p v q)
  | pi _ _ i j => exact .pi (i p v q) (j (raisedMap p) (up v) (eq q))
  | lam _ _ i j => exact .lam (i p v q) (j (raisedMap p) (up v) (eq q))

theorem Patch.plug (u : Patch (Raised F) T U) (v : Patch F a b) :
    Patch F (T.inst a) (U.inst b) := by
  apply u.sub
  · rintro X ⟨Y, h, rfl⟩
    rwa [← inst, inst_ren_succ]
  · intro i
    cases i with
    | zero => exact v
    | succ => exact .var
  · rintro X ⟨Y, h, rfl⟩
    rw [← inst, ← inst, inst_ren_succ, inst_ren_succ]


end FrontierResearch.DependentDomain
