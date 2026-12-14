import FrontierResearch.ResidualCall

namespace FrontierResearch.ResidualCall
open Tm Regular
open ContextStep (sh)
open NormalTelescope (prod)
open Uniqueness (view)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {p s : S} {A B X Y T : Tm S}
  {u a b c d f g m n r x y : Tm S} {σ : Nat → Tm S} {i j l : Nat} {H : Source S}

inductive Mark (P : Spec S) (H : Source S) : List (Tm S) → Tm S → Tm S → Prop
  | var {Γ i : _} : Mark P H Γ (var i) (var i)
  | sort {Γ s : _} : Mark P H Γ (sort s) (sort s)
  | app {Γ f g a c : _} : Mark P H Γ f g → Mark P H Γ a c → Mark P H Γ (app f a) (app g c)
  | lam {Γ A X b d : _} : Mark P H Γ A X → Mark P H (A :: Γ) b d →
      Mark P H Γ (lam A b) (lam X d)
  | pi {Γ A X B Y : _} : Mark P H Γ A X → Mark P H (A :: Γ) B Y →
      Mark P H Γ (pi A B) (pi X Y)
  | beta {Γ A b d a c : _} : From P H Γ A b a → Mark P H (A :: Γ) b d →
      Mark P H Γ a c → Mark P H Γ (app (lam A b) a) (d.inst c)

theorem Mark.id (m : Tm S) : Mark P H Γ m m := by
  induction m generalizing Γ with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j

theorem Mark.par (r : Mark P H Γ m n) : Par m n := by
  induction r with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j
  | beta _ _ _ i j => exact .beta i j

theorem Mark.red (r : Mark P H Γ m n) : Red m n := r.par.red

theorem Mark.move (r : Mark P H Γ m n) (x : D P Γ m T)
    (y : MapTo P .ordinary Γ Δ σ) : Mark P H Δ (m.sub σ) (n.sub σ) := by
  induction r generalizing Δ σ T with
  | var => exact .id _
  | sort => exact .sort
  | app _ _ i j =>
    cases view x with
    | app f a _ => exact .app (i f y) (j a y)
  | lam _ _ i j =>
    cases view x with
    | abs b p _ =>
      obtain ⟨_, a⟩ := domain p
      exact .lam (i a y) (j b (extend y (transport a y)))
  | pi _ _ i j =>
    cases view x with
    | prod a b _ _ => exact .pi (i a y) (j b (extend y (transport a y)))
  | beta g _ _ i j =>
    obtain ⟨_, _, a, b, u⟩ := call x
    rw [sub_inst]
    exact .beta (g.move y) (i b (extend y (transport a y))) (j u y)

theorem Mark.change (r : Mark P H Γ m n) (x : D P Γ m T)
    (y : MapTo P .ordinary Γ Δ Tm.var) : Mark P H Δ m n := by
  simpa only [sub_id] using r.move x y

theorem Mark.wk (r : Mark P H Γ m n) (x : D P Γ m T) (a : D P Γ A (Tm.sort s)) :
    Mark P H (A :: Γ) (sh m) (sh n) := by
  simp only [sh, ren_as_sub]
  apply r.move x
  refine ⟨(valid a).extend a, ?_⟩
  intro i X l
  rw [← ren_as_sub]
  exact .wk ((valid a).vars l) a

end FrontierResearch.ResidualCall
