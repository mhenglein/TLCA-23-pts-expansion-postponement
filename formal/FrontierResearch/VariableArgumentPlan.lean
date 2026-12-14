import FrontierResearch.VariableArgumentReplay

namespace FrontierResearch.VariableArgument
open Tm Regular
open CompatibleSubstitutions (Plan Head)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {m T : Tm S}
  {E : Nat → Demand} {K : Nat → Prop} {σ : Nat → Tm S}

/-- The old marked variables keep exact assignments. The old unmarked
    ones need only a reduct. No argument restriction is imposed here. -/
theorem includePlan (d : Plan P K Γ m T) (eq : ∀ i, K i → E i = .same) (σ : Nat → Tm S) :
    Check P E σ Γ m T .loose ∧ (Head K m → Check P E σ Γ m T .same) := by
  have step {K : Nat → Prop} {E : Nat → Demand} (eq : ∀ i, K i → E i = .same) :
      ∀ i, CompatibleSubstitutions.up K i → more E i = .same := by
    rintro (_|i) h
    · rfl
    exact eq i h
  induction d generalizing E σ with
  | ax a => exact ⟨.forget (.ax a),fun _ => .ax a⟩
  | start a =>
    refine ⟨.forget (.start a),fun h => ?_⟩
    have t := Check.start (E := E) (σ := σ) a
    rw [eq 0 h] at t
    exact t
  | wk _ a i =>
    have h := i (fun j => eq (j+1)) (fun j => σ (j+1))
    exact ⟨.wk h.1 a,fun g => .wk (h.2 ((CompatibleSubstitutions.headRen _ _).mp g)) a⟩
  | prod _ _ t i j =>
    have g := Check.prod (i eq σ).1 (j (step eq) (lift σ)).1 t
    exact ⟨g.forget,fun _ => g⟩
  | abs _ _ k i j =>
    have g := Check.abs ((i (step eq) (lift σ)).2 k) (j eq σ).1
    exact ⟨g.forget,fun _ => g⟩
  | app _ _ i j =>
    have g := i eq σ
    have a := (j eq σ).1
    exact ⟨.app g.1 a trivial,fun h => .app (g.2 h) a trivial⟩
  | reduce _ l i =>
    have g := i eq σ
    exact ⟨.reduce g.1 l,fun h => .reduce (g.2 h) l⟩

/-- All lookups keep their assignments, so even inferred product
    premises carry no extra obligation. In particular this covers the empty context. -/
theorem samePlan (h : R P Γ m T) (e : ∀ {i A}, Lookup Γ i A → E i = .same)
    (σ : Nat → Tm S) : Check P E σ Γ m T .same := by
  have step {E : Nat → Demand} {Γ : List (Tm S)} {X : Tm S}
      (e : ∀ {i A}, Lookup Γ i A → E i = .same) :
      ∀ {i A}, Lookup (X :: Γ) i A → more E i = .same := by
    intro i A l
    cases l with
    | zero => rfl
    | succ k => exact e k
  induction h generalizing E σ with
  | ax a => exact .ax a
  | start a =>
    have d := Check.start (E := E) (σ := σ) a
    rw [e .zero] at d
    exact d
  | wk _ y i _ => exact .wk (i (fun l => e (.succ l)) _) y
  | prod _ _ rule i j => exact .prod (i e _).forget (j (step e) _).forget rule
  | abs _ _ i j => exact .abs (i (step e) _) (j e _).forget
  | app _ _ i j => exact .app (i e _) (j e _).forget trivial
  | reduce _ _ l i => exact .reduce (i e _) l
  | conv bad => cases bad

end FrontierResearch.VariableArgument
