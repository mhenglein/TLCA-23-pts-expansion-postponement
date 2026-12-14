import CaptureLimit

/-! Compute to the first product with some parameters still open.
Fill these last parameters by exact R substitution, without any
normality or representation premise on their values. -/
namespace FrontierResearch.BinderCapture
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

def OpenCall (P : Spec S) (e : S) (p₀ : Tm S) :=
  ∃ Γ σ v N, Covered P Γ ∧ MapTo P .only Γ [] σ ∧
    D P Γ v (sort e) ∧ Reaches P Γ v (sort e) ∧
    Head v (dummy e N) ∧ v.sub σ = app p₀ (after e)

theorem included (r : Rules P e) (d : PairData P e p₀ I L) (u : Call P e p₀) :
    OpenCall P e p₀ := by
  have c := NeutralReflect.empty P
  exact ⟨[], var, _, L, ⟨_, _, c⟩, ⟨c.valid, fun g => by cases g⟩,
    Subject.sound (.app (B := sort e) d.typed (PredicateBinder.both r).2),
    u, d.exposes, sub_id _⟩

theorem project (p : Head m (dummy e L)) (q : Red m (dummy e T)) : Red L T := by
  obtain ⟨_, _, k, _, b⟩ := (p.factor q).pi_inv
  cases k
  have y := b.sub (Tm.single (sort e))
  rw [PredicateBinder.unshift, PredicateBinder.unshift] at y
  exact y

theorem succeeds (r : Rules P e) (six : Six P e lo)
    (d : PairData P e p₀ I L) (h : OpenCall P e p₀) : SomeSort P [] L := by
  obtain ⟨Γ, σ, v, N, c, x, y, n, j, l⟩ := h
  have t : ClosedSpecializes P e := (TwoActual.sixth r lo).mpr six
  have g := n.generated r t c r.ax
  obtain ⟨_, _, p, a⟩ := (HeadDelivery.firstProduct r t c g y j).2
  have q := j.red.sub σ
  rw [dummy, NormalTelescope.arrSub, sub, l] at q
  exact ⟨_, _, (project d.exposes q).trans (p.sub σ), transport a x⟩

theorem test (r : Rules P e) (lo : Nat) : Six P e lo ↔ Compare P e (OpenCall P e) := by
  constructor
  · intro s _ _ _ d h
    exact succeeds r s d h
  · intro h
    exact (HeadDelivery.callTest r lo).mpr (fun {_ _ _} d u => h d (included r d u))

end FrontierResearch.BinderCapture
