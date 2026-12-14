import FrontierResearch.FinitePlanCover
import FrontierResearch.FinitePlanEscape

namespace FrontierResearch.FinitePlan
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m A B T U : Tm S} {s : S}
variable {L K : List (Node S)} {X : Node S → Prop} {x : Node S}

/-- The particular witness family for completeness. Only its construction
    refers to R. In particular an actual R body is available at every member. -/
def Miss (P : Spec S) (x : Node S) :=
  D P x.ctx x.term (sort x.level) ∧
  (∃ Δ A p t b, x.ctx = A :: Δ ∧ R P Δ A (sort p) ∧ P.rule p x.level t ∧ R P x.ctx b x.term) ∧
  ¬ R P x.ctx x.term (sort x.level)

theorem eligible (h : Miss P x) : Request P x := by
  obtain ⟨d, ⟨_, _, _, _, _, e, a, r, b⟩, _⟩ := h
  exact ⟨d, _, _, _, _, _, e, Subject.sound a, r, Subject.sound b⟩

theorem build (h : Clear P (Miss P) Γ m T) (v : Valid P .only Γ) : R P Γ m T := by
  obtain ⟨_, plan, g⟩ := h
  induction plan with
  | ax a => exact v.sorts a
  | get l => exact v.vars l
  | prod _ _ r i j =>
    have a := i v (fun _ k => g (List.mem_append_left _ k))
    exact .prod a (j (v.extend a) (fun _ k => g (List.mem_append_right _ k))) r
  | @abs Γ A b B p q t _ _ _ _ d r i j =>
    have a := i v (fun _ k => g (.tail _ (List.mem_append_left _ k)))
    have u := j (v.extend a) (fun _ k => g (.tail _ (List.mem_append_right _ k)))
    have z : R P (A :: Γ) B (sort q) := by
      apply Classical.byContradiction
      exact fun no => g (.head _) ⟨d, ⟨Γ, A, p, t, b, rfl, a, r, u⟩, no⟩
    exact .abs u (.prod a z r)
  | app _ _ i j =>
    exact .app (i v (fun _ k => g (List.mem_append_left _ k)))
      (j v (fun _ k => g (List.mem_append_right _ k)))
  | reduce _ r i => exact .reduce rfl (i v g) r

theorem meetsMiss (P : Spec S) : Meets P (Miss P) := by
  intro x h L plan
  obtain ⟨_, _, _, _, _, _, _, _, b⟩ := h.2.1
  apply Classical.byContradiction
  intro no
  exact h.2.2 (build ⟨L, plan, fun y k a => no ⟨y, k, a⟩⟩ (valid b))

theorem seeded (bad : ¬ EP P) : Trap P (Miss P) := by
  obtain ⟨Γ, A, b, B, C, s, _, _, body, r, prod, _, all, _⟩ :=
    Repair.obstruction_iff.mp bad
  obtain ⟨p, q, t, a, u, rule⟩ := Clear.split (escape (meetsMiss P) prod)
  have ra := build a (valid prod)
  have rb := build u ((valid prod).extend ra)
  refine ⟨⟨⟨A :: Γ, C, q⟩, Subject.reduction (Subject.sound rb) r,
    ⟨Γ, A, p, t, b, rfl, ra, rule, body⟩, ?_⟩, fun _ h => eligible h, meetsMiss P⟩
  exact fun hc => all C .refl t (.prod ra hc rule)

/-- A test using only ordinary typing, raw reduction and the signature. -/
theorem criterion : ¬ EP P ↔ ∃ X, Trap P X :=
  ⟨fun bad => ⟨_, seeded bad⟩, fun ⟨_, t⟩ => failure t⟩

/-- In fact a single exact failure of this restricted kind suffices. -/
theorem singleMiss : ¬ EP P ↔ ∃ x, Miss P x :=
  ⟨fun bad => (seeded bad).1, fun ⟨_, h⟩ ep =>
    h.2.2 (Repair.exactSort (Repair.drop (ep _ _ _ h.1)))⟩

theorem exactPlan (v : Valid P .only Γ) :
    R P Γ m T ↔ Clear P (Miss P) Γ m T :=
  ⟨escape (meetsMiss P), fun h => build h v⟩

end FrontierResearch.FinitePlan
