import NeutralFinal

/-! Moving a normal expression from one telescope into a second one.
The cast reaches the original instance using only weak-head contractions. -/
namespace FrontierResearch.HeadDelivery
open Tm Regular
open ExtraArgument.Fixed (NF NonLam Passive)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B C X Y T U V m b n f a : Tm S} {i j : Nat} {s t : S}
  {σ τ : Nat → Tm S} {ρ κ : Nat → Nat}

open NormalTelescope
open NormalReturn (arr arrRen)
open ContextStep (sh)
open TwinStream (Head)
variable {e p q o : S} {Z : List (Tm S)} {w v w' : Params P}
  {M N F L Q K : Tm S}

open NeutralReflect (Covered more)

theorem headBeta (Z : List (Tm S)) (σ : Nat → Tm S) (m : Tm S) :
    Head (feed Z σ ((abs Z m).sub (skip Z σ))) (m.sub σ) := by
  induction Z generalizing σ m with
  | nil => exact .nil
  | cons A Z i =>
    have h := i (tail σ) (lam A m)
    rw [sub] at h
    exact (h.left _).trans (.cons .root (by rw [finish]; exact .nil))

/-- A, m and their telescope live in one world. X lives in a second,
independent telescope. Only the two specialized assignments have to agree. -/
theorem cast (r : Rules P e) (test : ClosedSpecializes P e) (c : Covered P Γ)
    (z : Tel P Z) (a : Supply P Z Γ σ)
    (d : R P Z A (sort e)) (n : NF A) (g : R P Z m A) (u : NF m)
    (w : Tel P Δ) (b : Supply P Δ Γ τ)
    (x : R P Δ X (sort e)) (v : NF X) (l : Conv (A.sub σ) (X.sub τ)) :
    ∃ Y q f, NF Y ∧ R P Δ Y (sort e) ∧ Supply P (Y :: Δ) Γ (add q τ) ∧
      R P (Y :: Δ) f (sh X) ∧ NF f ∧ NonLam f ∧
      Head (f.sub (add q τ)) (m.sub σ) := by
  let C := prod Z A
  let W := abs Z m
  let q := lam C (feed Z (fun i => sh (σ i)) (var 0))
  have hc : R P [] C (sort e) := closeProd r z d
  have hw : R P [] W C := closeAbs r z g d
  have nc : NF C := z.normalProd n
  have nw : NF W := z.normalAbs u
  obtain ⟨U, s, p, h⟩ := c.specializes r test z d n a
  have y := anywhere hc a.valid
  have j := Has.start y
  rw [closedRen hc] at j
  have k := (a.up y).use hc j
  rw [← ren_sub] at k
  have qt : R P Γ q (arr C U) :=
    .abs (.reduce rfl k (p.ren Nat.succ)) (.prod y (.wk h y) (r.left s))
  have nq : NF q := .lam nc ((a.up y).neutral 0).1
  have i := anywhere hc w.valid
  have t : R P Δ (arr C X) (sort e) := .prod i (.wk x i) (r.rule _)
  have nt : NF (arr C X) := .pi nc (v.ren _)
  have eq : Conv (arr C U) ((arr C X).sub τ) := by
    rw [arrSub, closed hc]
    obtain ⟨_, b, u⟩ := ((Conv.red p).symm.trans l).join
    exact .trans (.red (.pi .refl (b.ren _))) (.symm (.red (.pi .refl (u.ren _))))
  have start := Has.start t
  rw [arrRen, closedRen hc] at start
  have k' := Has.app start (anywhere hw (valid start))
  rw [inst_ren_succ] at k'
  refine ⟨_, q, _, nt, t, more b nq qt eq, k', .app .var nw (by intro _ _ eq; cases eq),
    (by intro _ _ eq; cases eq), ?_⟩
  change Head ((app (var 0) W).sub (add q τ)) _
  rw [sub, closed hw, sub, add]
  apply Head.cons .root
  unfold inst
  rw [feedSub, sub, Tm.single]
  have arg : (fun i => (sh (σ i)).sub (Tm.single W)) = σ := by
    funext i; exact inst_ren_succ _ _
  rw [arg]
  have beta := headBeta Z σ m
  rw [closed hw] at beta
  exact beta

end FrontierResearch.HeadDelivery
