import ProbeLoss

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

open Pivotal (Edge)
open NormalTelescope (system)

/-- All four outer stages have an exact R response after arbitrary
    independent reductions of T, f and d. Any permanently missed
    request must also be reachable after the inner beta contraction. -/
structure Exact (P : Spec S) (Γ : List (Tm S)) (e : S) (T b d : Tm S) : Prop where
  input : Input P Γ e T (lam T b) d
  typed : R P Γ (bridge e T (lam T b) d) (K e)
  bad : Bad P Γ e (bridge e T (lam T b) d)
  early : ∀ ⦃m⦄, Early e T (lam T b) d m → ∃ n, Red m n ∧ R P Γ n (sort e)
  immediate : R P Γ (b.inst d) (sort e)
  loss : ∃ n, Red (b.inst d) n ∧ ¬ Recover P Γ n
  exact : ∀ m, ¬ Recover P Γ m →
    (Red (app (bridge e T (lam T b) d) (identity e)) m ↔ Red (b.inst d) m)

theorem exactInput (r : Rules P e) (x : Input P Γ e T (lam T b) d) : Exact P Γ e T b d :=
  ⟨x, x.typed r, x.bad r, fun _ y => y.recover r x, (x.later r).1, (x.later r).2, lossIff r x⟩

structure Persistent (P : Spec S) (Γ : List (Tm S)) (e : S) (k : Tm S) : Prop where
  start : ∃ T b d, k = bridge e T (lam T b) d ∧ Exact P Γ e T b d
  every : ∀ ⦃m⦄, Red k m → uses m = 1 ∧ Bad P Γ e m ∧
    ∃ X c h, Red m (bridge e X (lam X c) h) ∧ Exact P Γ e X c h

theorem persistent (r : Rules P e) (x : Input P Γ e T (lam T b) d) :
    Persistent P Γ e (bridge e T (lam T b) d) := by
  refine ⟨⟨_, _, _, rfl, exactInput r x⟩, ?_⟩
  intro m v
  obtain ⟨X, g, h, p, y⟩ := restore r x v
  obtain ⟨c, rfl, _⟩ := y.intro
  have initial := x.bad r
  refine ⟨everyReduct r v, ⟨initial.1, GapTerm.down v initial.2.1, ?_⟩,
    X, c, h, p, exactInput r y⟩
  intro ok
  apply initial.2.2
  intro V t
  exact expandH ok (.app v .refl) t

/-- Uses only the graph calculation and C109 for the two implications. -/
theorem failure (r : Rules P e) : (¬ EP P) ↔ ∃ Γ k, Persistent P Γ e k := by
  constructor
  · intro n
    obtain ⟨_, _, _, _, u⟩ := (direct r).mp n
    obtain ⟨_, eq, _⟩ := u.intro
    cases eq
    exact ⟨_, _, persistent r u⟩
  · rintro ⟨_, _, p⟩
    exact refute (self r (p.every .refl).2.1)

theorem graph (r : Rules P e) : (¬ EP P) ↔ ∃ Γ, Edge P (point Γ e) (point Γ e) := by
  constructor
  · intro n
    obtain ⟨_, _, y⟩ := (failure r).mp n
    exact ⟨_, self r (y.every .refl).2.1⟩
  · rintro ⟨_, x⟩
    exact refute x

theorem universal : (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ ∃ Γ k, Persistent system Γ none k := by
  rw [← failure NormalTelescope.rules]
  exact (UpperCall.universal.literal.trans (UpperCall.criterion NormalTelescope.rules).literal.symm)

theorem single : (¬ EP Delay.P) ↔ ∃ Γ k, Persistent Delay.P Γ () k :=
  failure NormalTelescope.starRules

end FrontierResearch.IdentityProbe
