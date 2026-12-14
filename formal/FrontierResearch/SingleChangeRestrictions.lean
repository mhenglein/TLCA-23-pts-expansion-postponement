import FrontierResearch.SingleChange

namespace FrontierResearch.SingleChange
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
open NormalTelescope (seven sevenNF sevenFixed ClosedSpecializes)
open ClosedReturn (Lost appendLast)
open DependentDomain (Fit Apart)
variable {lo n : Nat} {W G₀ K D₀ Q : Tm S}

open TwinStream (Head)
open DependentDomain (Walk endpoints range Barrier Shortage)

/-- An assignment accessible from the old declaration which the new
    variable can use by reducing its own declaration. -/
def Align (P : Spec S) (Γ : List (Tm S)) (A Y : Tm S) :=
  ∃ U, Red Y U ∧ Walk (endpoints P Γ) A U

theorem returnUp (x : R P Γ Y (sort s)) (r : Red Y U) (d : R P (U :: Γ) C (sort p)) :
    R P (Y :: Γ) C (sort p) := by
  have m : MapTo P .only (U :: Γ) (Y :: Γ) var := by
    refine ⟨(valid x).extend x, ?_⟩
    intro i T h
    rw [sub_id]
    cases h with
    | zero => exact .reduce rfl (.start x) (r.ren _)
    | succ l => exact .wk ((valid x).vars l) x
  have z := transport d m
  rwa [sub_id] at z

theorem Change.misses (w : Change P Γ A Y C) : ¬ Align P Γ A Y := by
  obtain ⟨_, u⟩ := w.before
  obtain ⟨_, y⟩ := w.after
  obtain ⟨_, _, k, t, _⟩ := Pair.form u
  rintro ⟨_, r, v⟩
  obtain ⟨_, h, z⟩ := (DependentDomain.move (range _ _) v (v.sorted (range _ _) k) t).finish
  rw [h.fromSort] at z
  exact w.no .refl _ (returnUp y r z)

theorem Change.excludes (w : Change P Γ A Y C) (r : Red Y U) :
    ¬ endpoints P Γ U ∧ (Barrier U ∨ Shortage P Γ U) := by
  have m : ∀ {V}, Red Y V → ¬ endpoints P Γ V := fun h u =>
    w.misses ⟨_, h, .one (.stop u (w.compatible.trans (.red h)))⟩
  refine ⟨m r, Classical.or_iff_not_imp_left.mpr (fun t => Classical.byContradiction fun e => ?_)⟩
  obtain ⟨_, g, x⟩ := DependentDomain.Clear.ready (P := P) (Γ := Γ) (X := U) ⟨t, e⟩
  exact m (r.trans g) x

theorem Change.fault (w : Change P Γ A Y C) : Barrier A ∨ Shortage P Γ A := by
  obtain ⟨_, l, r⟩ := w.compatible.join
  exact (w.excludes r).2.imp (fun x => x.back l) (fun x => x.back l)

theorem Change.nonnormal (w : Change P Γ A Y C) : ¬ NF A :=
  fun h => w.misses ⟨_, h.down w.compatible.symm, .refl⟩

theorem Change.heads (w : Change P Γ A Y C) :
    ∃ D₀ E L T, Head A (pi D₀ E) ∧ Head Y (pi L T) ∧ Conv D₀ L ∧ Conv E T := by
  obtain ⟨_, y⟩ := w.after
  have b : ∃ X V, Red Y (pi X V) := by
    apply Classical.byContradiction
    intro n
    have np : NoPi Y := fun r => n ⟨_, _, r⟩
    by_cases h : ∃ s, Red Y (sort s)
    · obtain ⟨_, l⟩ := h
      exact w.misses ⟨_, l, .one (.literal (NF.sort.down (w.compatible.trans (.red l))))⟩
    exact (w.excludes .refl).1 (DependentDomain.add
      (.typ (.inert np (fun r => h ⟨_, r⟩)) (.inl np) y))
  obtain ⟨_, _, r⟩ := b
  obtain ⟨_, _, g⟩ := HeadFrame.readyOf (WeakHead.standard r)
  obtain ⟨_, l, q⟩ := (w.compatible.trans (.red r)).join
  obtain ⟨_, _, rfl, _⟩ := q.pi_inv
  obtain ⟨_, _, k⟩ := HeadFrame.readyOf (WeakHead.standard l)
  exact ⟨_, _, _, _, k, g, Uniqueness.piParts
    ((Conv.red k.red).symm.trans (w.compatible.trans (.red g.red)))⟩

theorem Change.dependent (w : Change P Γ A Y C) (r : Red C (sh U)) :
    ∀ t, ¬ R P (A :: Γ) (sh U) (sort t) := by
  obtain ⟨_, y⟩ := w.after
  intro t d
  have z := Thin.drop (valid y) d (m := U) .refl
  rw [Thin.lower] at z
  exact w.no r _ (.wk z y)


end FrontierResearch.SingleChange
