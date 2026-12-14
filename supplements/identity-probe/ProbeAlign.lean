import ProbePositive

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

/-- Permanent failure of arbitrary typability below a term survives
    changing to any of its reducts, using a new request if needed. -/
theorem further (x : ∃ n, Red m n ∧ ¬ Recover P Γ n) (p : Red m a) :
    ∃ n, Red a n ∧ ¬ Recover P Γ n := by
  obtain ⟨n, q, k⟩ := x
  obtain ⟨_, y, z⟩ := ((Conv.red p).symm.trans (.red q)).join
  refine ⟨_, y, ?_⟩
  rintro ⟨_, l, w⟩
  exact k ⟨_, z.trans l, w⟩

theorem downGood (x : GoodType P Γ T) (p : Red T X) : GoodType P Γ X := by
  intro Δ ρ w
  exact (x w).red (p.ren ρ)

/-- Synchronize three reductions. First choose a typed argument.
    Advance the lambda's annotation past the independent type reduction.
    Binder matching now recovers the exact introduction and input. -/
theorem align (r : Rules P e) (x : Input P Γ e T f d)
    (p : Red T X) (q : Red f g) (u : Red d h) :
    ∃ Y a b, Red X Y ∧ Red g a ∧ Red h b ∧ Input P Γ e Y a b := by
  have v := valid x.arg
  obtain ⟨b, rfl, _⟩ := x.intro
  obtain ⟨_, _, rfl⟩ := x.lambda
  obtain ⟨A, c, rfl, t, z⟩ := fromLam q
  obtain ⟨M, l, j⟩ := ((Conv.red p).symm.trans (.red t)).join
  obtain ⟨a, W, da, tw, y⟩ := (x.right.2.2.here v).empty u
  have rf := q.trans (.lam j .refl)
  obtain ⟨Y, b', E, C, _, m, _, bb, ec, eq, bd, prod, arg⟩ :=
    Functions.matchBinder (A := T) (B := sort e) (x.left.2.2.here v).empty rf y tw
  cases ec.fromSort
  obtain ⟨s, dom⟩ := domain prod
  have arrow := UpperCall.piSort r dom
  have toY := p.trans (l.trans m)
  have g' : Red (lam A c) (lam Y b') := .lam (j.trans m) bb
  have f' := q.trans g'
  have d' := u.trans da
  have body' : R P (Y :: Γ) b' (sort e) := .reduce rfl bd eq
  refine ⟨Y, _, a, l.trans m, g', da, ⟨s, dom⟩, downGood x.good toY,
    .abs body' arrow, arg, ?_, ?_, ⟨_, rfl, body'⟩, ?_,
    further x.loss (.app f' d')⟩
  · exact FirstGap.change (GapTerm.down f' x.left) (Subject.sound arrow) (.red (.pi toY .refl))
  · exact FirstGap.change (GapTerm.down d' x.right) (Subject.sound dom) (.red toY)
  · obtain ⟨_, _, e, _⟩ := fromLam d'
    exact ⟨_, _, e⟩

theorem restore (r : Rules P e) (x : Input P Γ e T f d)
    (u : Red (bridge e T f d) k) :
    ∃ X g h, Red k (bridge e X g h) ∧ Input P Γ e X g h := by
  obtain ⟨_, _, _, p, q, z, rfl⟩ := parts r u
  obtain ⟨_, _, _, i, j, l, y⟩ := align r x p q z
  exact ⟨_, _, _, .lam .refl (bodyStep i j l), y⟩

end FrontierResearch.IdentityProbe
