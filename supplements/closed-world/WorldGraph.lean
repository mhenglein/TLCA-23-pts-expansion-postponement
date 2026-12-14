import WorldPoint

namespace FrontierResearch.ClosedWorld
open Tm Regular Root
open Spines (Spine feed convRen renId changeH expandH feedRed Stuck neutralStep)
open Alternating (Node Pool Incl usePool)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
open UpperCall (Moves)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M J : Pool S}
  {Γ Δ Ξ Z : List (Tm S)} {ρ τ : Nat → Nat} {j : Nat}
  {X Y A B T U f d k i m n b : Tm S} {xs : List (Tm S)}

open Pivotal (add)
open NormalTelescope (system)
variable {x y : Node S}

/-- Same pivotal test as C033, applied to WorldTests.F instead of
    Alternating.F. The resulting edge relation is different. -/
def Edge (P : Spec S) (x y : Node S) :=
  ∃ M : Pool S, Incl (low P) M ∧ Incl M (high P) ∧ high P y ∧
    F P M x ∧ ¬ F P (add M y) x

theorem refute (p : Edge P x y) : ¬ EP P := by
  obtain ⟨M, l, _, v, g, no⟩ := p
  intro ep
  apply no
  apply anti P _ g
  rintro z (a | rfl)
  · exact a
  · exact l (collapse ep v)

def extra (P : Spec S) (e : S) (k : Tm S) := add (low P) ⟨[], k, K e⟩

theorem between (u : Upper P [] k (K e)) : Incl (extra P e k) (high P) := by
  rintro x (l | rfl)
  · exact included P l
  · exact u

theorem first (r : Rules P e) (u : Upper P [] k (K e)) :
    F P (extra P e k) (point e) := by
  apply passes r (empty P)
  apply accept (e := e) (between u)
  rintro x (l | rfl)
  · exact .inl l
  · exact .inr rfl

theorem upperI (r : Rules P e) : high P (point e) :=
  passes r (empty P) (accept (e := e) (included P) (fun _ h => .inl h))

theorem triple (r : Rules P e) (u : Upper P [] k (K e)) :
    Spine P (usePool (add (extra P e k) (point e))) [] (H e) [K e, k, identity e] (sort e) := by
  have ht := (ClosedReturn.fixed r).2.2.1
  have it := (ClosedReturn.fixed r).2.2.2
  have g := atK r (empty P).valid
  refine .cons (.red .refl) (Subject.sound ht) (Subject.sound g) (.inl (.inl (smallK r))) ?_
  change Spine _ _ _ (pi (K e) ((K e).ren Nat.succ)) _ _
  refine .cons (.red .refl) (Subject.sound (.prod g (.wk g g) (r.rule _)))
    u.typed (.inl (.inr rfl)) ?_
  rw [inst_ren_succ]
  exact .cons (.red .refl) (Subject.sound g) (Subject.sound it) (.inr rfl) (.nil (.red .refl))

theorem run (e : S) (k : Tm S) :
    Red (feed (identity e) [K e, k, identity e]) (app k (identity e)) :=
  .trans (.app (.app .beta .refl) .refl) (.app .beta .refl)

def Bad (P : Spec S) (e : S) (k : Tm S) :=
  Upper P [] k (K e) ∧ ¬ Alive P [] (app k (identity e))

theorem last (r : Rules P e) (bad : Bad P e k) :
    ¬ F P (add (extra P e k) (point e)) (point e) := by
  intro t
  apply bad.2
  intro W path
  obtain ⟨_, _, q, _, y⟩ := t.safe.here (empty P) (triple r bad.1) (endSort P _ e)
    ((run e k).trans path)
  exact ⟨_, q, _, y⟩

theorem self (r : Rules P e) (bad : Bad P e k) : Edge P (point e) (point e) :=
  ⟨extra P e k, fun _ h => .inl h, between bad.1, upperI r, first r bad.1, last r bad⟩

theorem failure (r : Rules P e) : (¬ EP P) ↔ ∃ k, Bad P e k := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro h
    apply no
    apply (criterion r).mpr
    intro k u
    exact Classical.byContradiction (p := Alive P [] (app k (identity e))) (fun z => h ⟨k, u, z⟩)
  · rintro ⟨_, bad⟩
    exact refute (self r bad)

theorem graph (r : Rules P e) : (¬ EP P) ↔ Edge P (point e) (point e) := by
  constructor
  · intro no
    obtain ⟨_, bad⟩ := (failure r).mp no
    exact self r bad
  · exact refute

theorem globalGraph : (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔
    Edge system (point none) (point none) :=
  (not_congr globalEP).trans (graph NormalTelescope.rules)

theorem starGraph : (¬ EP Delay.P) ↔ Edge Delay.P (point ()) (point ()) :=
  graph NormalTelescope.starRules

end FrontierResearch.ClosedWorld
