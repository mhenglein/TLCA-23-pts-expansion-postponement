import FrontierResearch.ExtraArgument.Literal.Certificate
import FrontierResearch.ExtraArgument.Literal.Unfold
import FrontierResearch.ExtraArgument.Literal.Handler

namespace FrontierResearch.ExtraArgument.Literal
open Tm Regular
open PairWitness (up old)
open PairWitness.Controls (S Q E e r)
open Guard (changeSort)

def useAction (φ : Env) (m : Term) : T := (changeSort old (read φ m)).inst action
def W (φ : Env) (i : Nat) := useAction φ (stage 1 i)
def B (φ : Env) (i : Nat) := useAction φ (stage 0 i)

variable {φ : Env}

theorem typed (g : Means table φ) : R Q ctx (W φ 0) E := by
  have d := PairWitness.embed () (seed g)
  have eq : changeSort old (read φ handler) = actionTy := by
    unfold handler pow arr node up
    simp only [ren, Nat.succ_eq_add_one, read, s, g.star]
    rfl
  change R Q [changeSort old (read φ handler)] (changeSort old (read φ (stage 1 0))) E at d
  rw [eq] at d
  refine transport d (σ := single action) ⟨valid actionTyped, ?_⟩
  intro i A lookup
  cases lookup with
  | zero => rw [← inst, inst_ren_succ]; exact actionTyped
  | succ j => cases j

private theorem map (g : Means table φ) {m n : Term} (h : Red m n) :
    Red (useAction φ m) (useAction φ n) :=
  Red.sub (Guard.reduces old (readRed g.closed h)) (single action)

theorem expose (g : Means table φ) (i : Nat) :
    Red (W φ i) (pi (W φ (i+1)) (app (up (B φ (i+1))) (var 0))) := by
  have d := map g (unfoldStage 1 i (.inl rfl))
  change Red (W φ i) (useAction φ (node (stage 1 (i+1)) (stage 0 (i+1)))) at d
  unfold useAction node up at d
  simp only [read, readRen g.closed, changeSort, Guard.renames, inst, sub, sub_ren_succ, lift] at d
  exact d

theorem familyStep (g : Means table φ) (i : Nat) :
    Red (B φ i) (app (app action (W φ (i+1))) (B φ (i+1))) :=
  map g (unfoldStage 0 i (.inr rfl))

/-- The first argument can depend on y. The last argument is literally
    λd:r.y. The head is always the unique declaration, index 1 under y. -/
def Visit (m X : T) :=
  ∃ a, Red m (pi X (app (app (var 1) a) (lam (sort r) (var 1)))) ∧
    ∀ z, ¬ Conv a (up z)

theorem visit (g : Means table φ) (i : Nat) : Visit (W φ i) (W φ (i+1)) := by
  obtain ⟨a, h⟩ := fire (up (W φ (i+2))) (up (B φ (i+2)))
  refine ⟨arg a, (expose g i).trans (.pi .refl ?_), dependent a⟩
  exact .trans (.app ((familyStep g (i+1)).ren Nat.succ) .refl) h

theorem allSorted (g : Means table φ) (i : Nat) : ∃ t, D Q ctx (W φ i) (sort t) := by
  induction i with
  | zero => exact ⟨_, Subject.sound (typed g)⟩
  | succ i ih =>
    obtain ⟨_, d⟩ := ih
    exact domain (Subject.reduction d (expose g i))

/-- One ordinary seed in a one-declaration prefix, already typable in R.
    The stream is fixed before quantifying over the index. -/
theorem counterexample :
    ∃ w : Nat → T, R Q ctx (w 0) E ∧ D Q ctx (w 0) E ∧
      (∀ i, ∃ t, D Q ctx (w i) (sort t)) ∧
      ∀ i, ∃ a, Red (w i) (pi (w (i+1)) (app (app (var 1) a) (lam (sort r) (var 1)))) ∧
        ∀ z, ¬ Conv a (up z) := by
  obtain ⟨ψ, g⟩ := built tableOK
  exact ⟨W ψ, typed g, Subject.sound (typed g), allSorted g, visit g⟩

theorem noDescent {α : Type} (rel : α → α → Prop) (wf : WellFounded rel) :
    ¬ ∃ rank : T → α, ∀ m X : T, (∃ t, D Q ctx m (sort t)) → Visit m X → rel (rank X) (rank m) := by
  rintro ⟨rank, lower⟩
  obtain ⟨w, _, _, d, v⟩ := counterexample
  have go (x : α) (h : Acc rel x) : ∀ i, x = rank (w i) → False := by
    induction h with
    | intro x _ ih =>
      intro i eq
      subst x
      exact ih _ (lower _ _ (d i) (v i)) (i+1) rfl
  exact go _ (wf.apply _) 0 rfl

end FrontierResearch.ExtraArgument.Literal
