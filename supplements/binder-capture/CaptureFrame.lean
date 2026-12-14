import CaptureOpen

/-! An unrepresentable product domain can exclude raw templates while
preserving and reflecting the question about the codomain. -/
namespace FrontierResearch.BinderCapture
universe w
open Tm Regular
open ExtraArgument.Fixed (NF NonLam Passive)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B C X Y T U V m b n f a : Tm S} {i j : Nat} {s t : S}
  {σ τ : Nat → Tm S} {ρ κ : Nat → Nat}

open ContextStep (sh)
open TwinStream (Head)
open NeutralReflect (Generated)

open NormalTelescope (Rules ClosedSpecializes dummy)
open PredicateBinder (PairData Compare after)
open SingleChange (SomeSort)
open NeutralReflect (Covered)
open HeadDelivery (Reaches Call)
open TwoActual (Six)
variable {e : S} {I L v p₀ : Tm S} {lo : Nat}

open Guard (changeSort)
open NormalReturn (arr)

theorem reindexNF {Z : Type w} (f : S → Z) (n : NF m) : NF (changeSort f m) := by
  induction n with
  | var => exact .var
  | sort => exact .sort
  | pi _ _ i j => exact .pi i j
  | lam _ _ i j => exact .lam i j
  | @app g a _ _ u i j =>
    refine .app i j ?_
    intro _ _ p
    cases g <;> cases p
    exact u rfl

theorem productOutside (v : Outside A) : Outside (pi A B) := by
  rintro ⟨_, l, x⟩
  obtain ⟨_, _, rfl, u, _⟩ := l.pi_inv
  obtain ⟨_, _, _, n, _, h, rfl, _⟩ := x.pi
  exact v ⟨_, u, .put n h⟩

theorem arrowSort (r : Rules P e) (x : R P Γ A (sort e)) (y : R P Γ C (sort s)) :
    R P Γ (arr A C) (sort e) :=
  .prod x (.wk y x) (r.left _)

theorem arrowIff (r : Rules P e) (x : R P [] A (sort e)) :
    SomeSort P [] (arr A C) ↔ SomeSort P [] C := by
  constructor
  · rintro ⟨_, _, l, t⟩
    obtain ⟨_, _, rfl, p, q⟩ := l.pi_inv
    obtain ⟨_, y⟩ := codomain t
    have f := PersistentSorting.bottomTyped (P := P) r.ax (r.rule e)
    have a := Has.app f x
    have u := instantiate y (.reduce rfl a p)
    have w := q.sub (Tm.single (app (PersistentSorting.bottom e) A))
    rw [PredicateBinder.unshift] at w
    exact ⟨_, _, w, u⟩
  · rintro ⟨_, _, l, t⟩
    exact ⟨_, _, .pi .refl (l.ren Nat.succ), arrowSort r x t⟩

end FrontierResearch.BinderCapture
