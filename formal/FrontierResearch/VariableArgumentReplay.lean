import FrontierResearch.VariableArgumentDemand

namespace FrontierResearch.VariableArgument
open Tm Regular Repair
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {A B a b m T X : Tm S}
  {s : S} {σ : Nat → Tm S} {r : Demand} {E : Nat → Demand}

/-- The term, type and context indices describe the original proof.
    The substitution index checks which arguments will still be variables. -/
inductive Check (P : Spec S) : (Nat → Demand) → (Nat → Tm S) →
    List (Tm S) → Tm S → Tm S → Demand → Prop
  | ax {E σ s t : _} : P.ax s t → Check P E σ [] (sort s) (sort t) .same
  | start {E σ Γ A s : _} : R P Γ A (sort s) →
      Check P E σ (A :: Γ) (var 0) (A.ren Nat.succ) (E 0)
  | wk {E σ Γ m T A s r : _} :
      Check P (fun i => E (i+1)) (fun i => σ (i+1)) Γ m T r → R P Γ A (sort s) →
      Check P E σ (A :: Γ) (m.ren Nat.succ) (T.ren Nat.succ) r
  | prod {E σ Γ A B s t u : _} :
      Check P E σ Γ A (sort s) .loose →
      Check P (more E) (lift σ) (A :: Γ) B (sort t) .loose → P.rule s t u →
      Check P E σ Γ (pi A B) (sort u) .same
  | abs {E σ Γ A b B s : _} :
      Check P (more E) (lift σ) (A :: Γ) b B .same →
      Check P E σ Γ (pi A B) (sort s) .loose → Check P E σ Γ (lam A b) (pi A B) .same
  | change {E σ Γ A b B s : _} :
      Check P (more E) (lift σ) (A :: Γ) b B .tracked →
      Check P E σ Γ (pi A B) (sort s) .loose → Check P E σ Γ (lam A b) (pi A B) .tracked
  | app {E σ Γ f a A B r : _} :
      Check P E σ Γ f (pi A B) r → Check P E σ Γ a A .loose → Allows r (a.sub σ) →
      Check P E σ Γ (app f a) (B.inst a) r
  | reduce {E σ Γ m A B r : _} : Check P E σ Γ m A r → Red A B → Check P E σ Γ m B r
  | track {E σ Γ m T : _} : Check P E σ Γ m T .same → Check P E σ Γ m T .tracked
  | forget {E σ Γ m T r : _} : Check P E σ Γ m T r → Check P E σ Γ m T .loose

theorem Check.original (d : Check P E σ Γ m T r) : R P Γ m T := by
  induction d with
  | ax h => exact .ax h
  | start h => exact .start h
  | wk _ a i => exact .wk i a
  | prod _ _ h i j => exact .prod i j h
  | abs _ _ i j | change _ _ i j => exact .abs i j
  | app _ _ _ i j => exact .app i j
  | reduce _ l i => exact .reduce rfl i l
  | track _ i | forget _ i => exact i

theorem Check.replay (d : Check P E σ Γ m T r) (v : Images P Γ Δ σ E) :
    Gets P Δ r (m.sub σ) (T.sub σ) := by
  induction d generalizing Δ with
  | ax a => exact .same (v.ok.sorts a) _
  | start => exact v.get .zero
  | wk _ _ i =>
    rw [sub_ren _ Nat.succ,sub_ren _ Nat.succ]
    exact i v.tail
  | prod _ _ rule i j =>
    have a := exactSort (i v).infer
    have b := exactSort (j (v.extend a)).infer
    exact .same (.prod a b rule) _
  | @abs _ _ _ A b B s _ _ i j =>
    have p : R P Δ (pi (A.sub _) (B.sub _)) (sort s) := exactSort (j v).infer
    obtain ⟨_,a⟩ := domain p
    exact .same (.abs (i (v.extend a)).precise p) _
  | @change _ _ _ A b B s _ _ i j =>
    have p : R P Δ (pi (A.sub _) (B.sub _)) (sort s) := exactSort (j v).infer
    obtain ⟨_,a⟩ := domain p
    exact (i (v.extend a)).abstract p
  | app _ _ h i j =>
    rw [sub_inst]
    exact (i v).apply (j v).infer h
  | reduce _ l i =>
    obtain ⟨_,c,g⟩ := i v
    obtain ⟨_,p,h⟩ := c.project (l.sub _)
    exact ⟨_,p,.reduce rfl g h⟩
  | track _ i => exact .same (i v).precise _
  | forget _ i => exact (i v).infer

def first (q : Demand) : Nat → Demand
  | 0 => q
  | _+1 => .same

abbrev one := first .tracked

variable {q : Demand}

theorem plugAt (d : Check P (first q) (single a) (A :: Γ) b B r)
    (y : R P Γ a X) (p : Rel q A X) :
    Gets P Γ r (b.inst a) (B.inst a) := by
  apply d.replay (Δ := Γ)
  refine ⟨valid y,?_⟩
  intro i D l
  cases l with
  | zero =>
    rw [← Tm.inst, inst_ren_succ]
    exact ⟨_,p,y⟩
  | succ l =>
    rw [← Tm.inst, inst_ren_succ]
    exact .same ((valid y).vars l) _

theorem plug (d : Check P one (single a) (A :: Γ) b B r) (y : R P Γ a X) (p : Change A X) :
    Gets P Γ r (b.inst a) (B.inst a) := plugAt d y p

theorem move (d : Check P one var (A :: Γ) b B r) (x : R P Γ X (sort s)) (p : Change A X) :
    Gets P (X :: Γ) r b B := by
  have v : Images P (A :: Γ) (X :: Γ) var one := by
    refine ⟨(valid x).extend x,?_⟩
    intro i D l
    rw [sub_id]
    cases l with
    | zero => exact ⟨_,p.ren Nat.succ,.start x⟩
    | succ l => exact .same (.wk ((valid x).vars l) x) _
  simpa only [sub_id] using d.replay v

end FrontierResearch.VariableArgument
