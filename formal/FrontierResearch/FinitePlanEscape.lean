import FrontierResearch.FinitePlan

namespace FrontierResearch.FinitePlan
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m A B T U : Tm S} {s : S}
variable {L K : List (Node S)} {X : Node S → Prop} {x : Node S}

/-- A plan that asks for no member of X. -/
def Clear (P : Spec S) (X : Node S → Prop) (Γ : List (Tm S)) (m T : Tm S) :=
  ∃ L, Plan P Γ m T L ∧ ∀ ⦃x⦄, x ∈ L → ¬ X x

theorem Clear.ordinary (h : Clear P X Γ m T) (v : Valid P .ordinary Γ) : D P Γ m T := by
  obtain ⟨_, p, _⟩ := h
  exact FinitePlan.ordinary p v

theorem Clear.prod {p q t} (a : Clear P X Γ A (sort p))
    (b : Clear P X (A :: Γ) B (sort q)) (r : P.rule p q t) :
    Clear P X Γ (pi A B) (sort t) := by
  obtain ⟨_, u, h⟩ := a
  obtain ⟨_, v, g⟩ := b
  exact ⟨_, .prod u v r, fun _ k => (List.mem_append.mp k).elim (fun i => h i) (fun i => g i)⟩

theorem Clear.app {f a} (u : Clear P X Γ f (pi A B)) (v : Clear P X Γ a A) :
    Clear P X Γ (app f a) (B.inst a) := by
  obtain ⟨_, p, h⟩ := u
  obtain ⟨_, q, g⟩ := v
  exact ⟨_, .app p q, fun _ k => (List.mem_append.mp k).elim (fun i => h i) (fun i => g i)⟩

theorem Clear.reduce (h : Clear P X Γ m T) (r : Red T U) : Clear P X Γ m U := by
  obtain ⟨_, p, g⟩ := h
  exact ⟨_, .reduce p r, g⟩

theorem Clear.split (h : Clear P X Γ (pi A B) T) :
    ∃ p q t, Clear P X Γ A (sort p) ∧ Clear P X (A :: Γ) B (sort q) ∧ P.rule p q t := by
  obtain ⟨_, a, g⟩ := h
  generalize e : pi A B = m at a
  induction a with
  | prod u v r =>
    cases e
    exact ⟨_, _, _, ⟨_, u, fun _ k => g (List.mem_append_left _ k)⟩,
      ⟨_, v, fun _ k => g (List.mem_append_right _ k)⟩, r⟩
  | reduce _ _ i => exact i g e
  | _ => cases e

theorem Clear.outside (m : Meets P X) (h : Clear P X x.ctx x.term (sort x.level)) : ¬ X x := by
  intro a
  obtain ⟨_, p, g⟩ := h
  obtain ⟨_, k, b⟩ := m a p
  exact g k b

/-- Preserve exact lookup, even when passing under a source binder. -/
def Emb (Γ Δ : List (Tm S)) (ρ : Nat → Nat) :=
  ∀ ⦃i T⦄, Lookup Γ i T → Lookup Δ (ρ i) (T.ren ρ)

theorem Emb.up {ρ} (e : Emb Γ Δ ρ) : Emb (A :: Γ) (A.ren ρ :: Δ) (under ρ) := by
  have sh (m : Tm S) : (m.ren Nat.succ).ren (under ρ) = (m.ren ρ).ren Nat.succ := by
    rw [ren_ren, ren_ren]; rfl
  intro i T h
  cases h with
  | zero => rw [sh]; exact .zero
  | succ k => rw [sh]; exact .succ (e k)

/-- No invariance of X under weakening is needed. Extract the plan in the
    destination context. In the lambda case consume the formation subplan. -/
theorem escapeAt (meet : Meets P X) (d : R P Γ m T) {ρ}
    (e : Emb Γ Δ ρ) (v : Valid P .ordinary Δ) : Clear P X Δ (m.ren ρ) (T.ren ρ) := by
  induction d generalizing Δ ρ with
  | ax a => exact ⟨_, .ax a, fun _ k => by cases k⟩
  | start => exact ⟨_, .get (e .zero), fun _ k => by cases k⟩
  | wk _ _ i _ =>
    rw [ren_ren, ren_ren]
    apply i _ v
    intro n T l
    have k := e (.succ l)
    rwa [ren_ren] at k
  | prod _ _ r i j =>
    have a := i e v
    exact a.prod (j e.up (v.extend (a.ordinary v))) r
  | @abs Γ A b B s _ _ i j =>
    obtain ⟨p, q, _, a, c, r⟩ := Clear.split (A := A.ren ρ) (B := B.ren (under ρ)) (j e v)
    have w := v.extend (a.ordinary v)
    have out := Clear.outside (x := ⟨_, _, q⟩) meet c
    obtain ⟨_, u, h⟩ := a
    obtain ⟨_, z, g⟩ := i e.up w
    refine ⟨_, .abs u z (c.ordinary w) r, ?_⟩
    intro x k
    rcases List.mem_cons.mp k with rfl | f
    · exact out
    · exact (List.mem_append.mp f).elim (fun l => h l) (fun l => g l)
  | app _ _ i j => rw [ren_inst]; exact (i e v).app (j e v)
  | conv bad => cases bad
  | reduce _ _ r i => exact (i e v).reduce (r.ren _)

theorem escape (meet : Meets P X) (d : R P Γ m T) : Clear P X Γ m T := by
  have e : Emb Γ Γ id := by
    intro i U l
    rwa [Spines.renId]
  simpa only [Spines.renId] using escapeAt meet d e (valid (Subject.sound d))

theorem excluded (meet : Meets P X) (a : X x) : ¬ R P x.ctx x.term (sort x.level) :=
  fun d => Clear.outside meet (escape meet d) a

theorem failure (t : Trap P X) : ¬ EP P := by
  obtain ⟨x, a⟩ := t.1
  intro ep
  exact excluded t.2.2 a (Repair.exactSort (Repair.drop (ep _ _ _ (t.2.1 a).1)))

end FrontierResearch.FinitePlan
