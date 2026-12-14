import EdgeBridge
import FrontierResearch.UpperCallFinal

namespace FrontierResearch.IdentityProbe
open Tm Regular Root Spines Alternating IdentityEdge
open FirstGap (Upper Lower)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H body)
open ContextStep (sh)
open PredicateUse (count uses)
open HeadCall (Recover)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {Γ Δ : List (Tm S)}
  {X Y A B T U f d k i m n a b c g h : Tm S}

/-- Exact source data. The sort in which T is recovered is allowed
    to differ from the sort in which it is first presented. -/
structure Input (P : Spec S) (Γ : List (Tm S)) (e : S) (T f d : Tm S) : Prop where
  domain : ∃ s, R P Γ T (sort s)
  good : GoodType P Γ T
  fn : R P Γ f (pi T (sort e))
  arg : R P Γ d T
  left : Upper P Γ f (pi T (sort e))
  right : Upper P Γ d T
  intro : ∃ b, f = lam T b ∧ R P (T :: Γ) b (sort e)
  lambda : ∃ X c, d = lam X c
  loss : ∃ n, Red (app f d) n ∧ ¬ Recover P Γ n

theorem source (x : UpperCall.Direct P e) : ∃ Γ T f d, Input P Γ e T f d := by
  obtain ⟨Γ, T, b, X, c, s, t, safe, w, prod, j, u, v, n, l, bad⟩ := x
  refine ⟨Γ, T, _, _, ⟨_, t⟩, ?_, .abs w prod, j, u, v, ⟨b, rfl, w⟩,
    ⟨X, c, rfl⟩, n, .trans .beta l, bad⟩
  intro Δ ρ future V step
  obtain ⟨_, _, y, z, d⟩ := (safe future).empty step
  change Red (sort s) _ at z
  cases z.fromSort
  exact ⟨_, _, y, d⟩

theorem Input.bad (r : Rules P e) (x : Input P Γ e T f d) :
    Bad P Γ e (bridge e T f d) := by
  have v := valid x.arg
  refine ⟨v, bridgeUpper r v x.good x.left x.right, ?_⟩
  intro ok
  obtain ⟨n, path, lost⟩ := x.loss
  obtain ⟨_, _, p, _, y⟩ := ok ((ClosedReturn.reveal e T f d).trans path)
  exact lost ⟨_, p, _, y⟩

theorem Input.typed (r : Rules P e) (x : Input P Γ e T f d) :
    R P Γ (bridge e T f d) (K e) := by
  obtain ⟨_, t⟩ := x.domain
  have h := anywhere (ClosedReturn.fixed r).2.2.1 (valid t)
  have i : R P (H e :: Γ) (var 0) (H e) := .start h
  have w := ClosedReturn.applyId i (.wk (UpperCall.piSort r t) h) (.wk x.fn h)
  exact .abs (.app (B := sort e) w (.wk x.arg h)) (atK r (valid t))

theorem Input.ep (r : Rules P e) (x : Input P Γ e T f d) : ¬ EP P :=
  refute (self r (x.bad r))

theorem direct (r : Rules P e) : (¬ EP P) ↔ ∃ Γ T f d, Input P Γ e T f d :=
  ⟨fun h => source ((UpperCall.criterion r).literal.mp h),
    by rintro ⟨_, _, _, _, h⟩; exact h.ep r⟩

end FrontierResearch.IdentityProbe
