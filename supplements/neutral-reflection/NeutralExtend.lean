import NeutralCover
import FrontierResearch.HeadFrame
import FrontierResearch.VisibleArgument

/-! Extending the source by a declaration represented by a fresh call. -/
namespace FrontierResearch.NeutralReflect
open Tm Regular
open ExtraArgument.Fixed (NF NonLam Passive)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B C X Y T U V m b n f a : Tm S} {i j : Nat} {s t : S}
  {σ τ : Nat → Tm S} {ρ κ : Nat → Nat}

open PrincipalSupply (Weak WN Spine Principal)
open NormalTelescope (Rules ClosedSpecializes)
open VisibleArgument (AtHead)
variable {e : S}

def push (f : Tm S) (σ : Nat → Tm S) : Nat → Tm S
  | 0 => f
  | i+1 => (σ i).ren Nat.succ

theorem older (m f : Tm S) (σ : Nat → Tm S) :
    (m.ren Nat.succ).sub (push f σ) = (m.sub σ).ren Nat.succ := by
  rw [sub_ren, ren_sub]; rfl

/-- A constant function returns the prescribed term after ignoring the
whole argument list. Even occurrences of the head in those arguments are safe. -/
theorem eraseHead (z : AtHead 0 f) (m : Tm S) :
    ∃ b, ∀ τ : Nat → Tm S, τ 0 = b → Red (f.sub τ) m := by
  induction z generalizing m with
  | var => exact ⟨m, fun τ e => by rw [sub, e]; exact .refl⟩
  | @app g a _ ih =>
    obtain ⟨b, u⟩ := ih (lam (var 0) (m.ren Nat.succ))
    refine ⟨b, ?_⟩
    intro τ e
    have k := Red.app (u τ e) (Red.refl (t := a.sub τ))
    have l := k.trans .beta
    rwa [inst_ren_succ] at l

theorem extendDecoder (c : Decoder σ τ) (z : AtHead 0 f) :
    ∃ ι, Decoder (push f σ) ι := by
  obtain ⟨b, u⟩ := eraseHead z (var 0)
  refine ⟨push b τ, ?_⟩
  rintro (_ | i)
  · exact u _ rfl
  · rw [push, older]
    exact (c i).ren Nat.succ

theorem greatest (d : Spine P Γ f T) (g : Insert Γ Δ ρ) (u : R P Δ (f.ren ρ) U) :
    Red (T.ren ρ) U := by
  induction d generalizing U with
  | start l => exact Pair.varInv u (g.keep l)
  | next _ j _ _ i =>
    obtain ⟨_, _, x, _, v⟩ := Pair.appInv u
    obtain ⟨_, _, eq, _, b⟩ := ((j.ren ρ).factor (i x)).pi_inv
    cases eq
    rw [ren_inst]
    exact (b.sub (single _)).trans v

theorem spineSub (d : Spine P (Y :: Γ) f T) (z : AtHead 0 f)
    (p : Passive σ) (k : MapTo P .ordinary Γ Δ σ) (x : D P Δ (Y.sub σ) (sort s)) :
    Spine P (Y.sub σ :: Δ) (f.sub (lift σ)) (T.sub (lift σ)) := by
  generalize ee : Y :: Γ = Ξ at d
  induction d with
  | start l =>
    cases z
    subst Ξ
    cases l
    rw [sub_ren_succ]
    exact .start .zero
  | next _ j n d ih =>
    cases z with
    | app zz =>
      have v := ih zz
      subst_vars
      rw [sub_inst]
      exact .next v (HeadFrame.mapHead j (lift σ)) (n.sub p.lifted)
        (transport d (Regular.extend k x))

theorem pushMap (k : Map P Γ Δ σ) (z : AtHead 0 f)
    (p : NF f) (q : NonLam f) (d : Spine P (Y :: Δ) f T)
    (l : Red ((A.sub σ).ren Nat.succ) T) :
    Map P (A :: Γ) (Y :: Δ) (push f σ) := by
  obtain ⟨_, c⟩ := k.decoder
  refine ⟨?_, extendDecoder c z, ?_⟩
  · rintro (_ | i)
    · exact ⟨p, q⟩
    · exact ⟨(k.passive i).1.ren _, NonLam.ren (k.passive i).2 _⟩
  · rintro Ξ ρ (_ | i) U g u
    · refine ⟨_, .zero, ?_⟩
      rw [older]
      exact (l.ren ρ).trans (greatest d g u)
    · rw [push, ren_ren] at u
      obtain ⟨X, x, w⟩ := k.bound g.tail u
      refine ⟨_, .succ x, ?_⟩
      rw [older, ren_ren]
      exact w

theorem weakCons (w : Weak Δ) (y : WN Y) : Weak (Y :: Δ) := by
  have sh {m : Tm S} (h : WN m) : WN (m.ren Nat.succ) := by
    obtain ⟨_, r, x⟩ := h
    exact ⟨_, r.ren _, x.ren _⟩
  intro i A l
  cases l with
  | zero => exact sh y
  | succ g => exact sh (w g)

/-- The fresh head has a normal declaration. Its application arguments
may refer to older variables and even to the new head. The principal
return must be below the source declaration, not merely convertible. -/
def Generated (P : Spec S) (Γ : List (Tm S)) (A : Tm S) :=
  ∃ Y s f T, NF Y ∧ D P Γ Y (sort s) ∧ AtHead 0 f ∧ Spine P (Y :: Γ) f T ∧
    Red (A.ren Nat.succ) T

theorem Covered.add (r : Rules P e) (test : ClosedSpecializes P e)
    (c : Covered P Γ) (a : R P Γ A (sort t)) (w : Generated P Γ A) :
    Covered P (A :: Γ) := by
  obtain ⟨Δ, σ, h⟩ := c
  obtain ⟨Y, s, f, T, n, u, z, d, l⟩ := w
  have ny := n.sub h.back.passive
  have dy := transport u h.forward
  have y := (PrincipalSupply.weak r test h.target h.weak ny dy).sort
  have v := h.target.extend y
  have weak : Weak (Y.sub σ :: Δ) := weakCons h.weak ⟨_, .refl, ny⟩
  have p := spineSub d z h.back.passive h.forward dy
  have g := (PrincipalSupply.through r test v weak p).1
  have j := l.sub (lift σ)
  rw [sub_ren_succ] at j
  have b := pushMap h.back (z.sub (show lift σ 0 = var 0 from rfl)) g.nf g.head p j
  refine ⟨_, _, h.valid.extend a, weak, v, ⟨h.forward.valid.extend dy, ?_⟩, b⟩
  intro i X k
  cases k with
  | zero =>
    rw [older]
    exact .conv rfl (Subject.sound g.typed) (.wk (transport (Subject.sound a) h.forward) dy)
      (.symm (.red j))
  | succ k =>
    rw [older]
    exact .wk (h.forward.vars k) dy

theorem generatedWN (a : R P Γ A (sort t)) (n : WN A) : Generated P Γ A := by
  obtain ⟨Y, l, y⟩ := n
  exact ⟨_, _, _, _, y, Subject.reduction (Subject.sound a) l,
    .var, .start .zero, l.ren Nat.succ⟩

/-- An arbitrary number of successive additions, each in its actual prefix. -/
inductive Built (P : Spec S) : List (Tm S) → Prop where
  | nil : Built P []
  | cons {A Γ t : _} : Built P Γ → R P Γ A (sort t) → Generated P Γ A → Built P (A :: Γ)

theorem Built.covered (r : Rules P e) (test : ClosedSpecializes P e)
    (b : Built P Γ) : Covered P Γ := by
  induction b with
  | nil => exact ⟨_, _, empty P⟩
  | cons _ a w i => exact i.add r test a w

theorem weakBuilt (v : Valid P .only Γ) (w : Weak Γ) : Built P Γ := by
  induction Γ with
  | nil => exact .nil
  | cons A Γ i =>
    obtain ⟨_, a⟩ := ProductHead.previous (v.vars .zero)
    exact .cons (i (valid a) (fun k => PrincipalSupply.lower (w (.succ k)))) a
      (generatedWN a (PrincipalSupply.lower (w .zero)))

/-- A normal abstraction and a normal argument can generate a declaration
with no normal form. Only the displayed product and argument need D typings. -/
theorem generatedCall (p : NF (lam A B)) (q : NF a)
    (x : D P Γ (pi A B) (sort t)) (y : D P Γ a A)
    (l : Red T (B.inst a)) : Generated P Γ T := by
  cases p with
  | lam left right =>
    refine ⟨_, _, app (var 0) (a.ren Nat.succ), _, .pi left right, x, .app .var,
      .next (.start .zero) .nil (q.ren _) (.wk y x), ?_⟩
    simpa only [ren_inst] using l.ren Nat.succ

end FrontierResearch.NeutralReflect
