import FrontierResearch.DependentReadCross

namespace FrontierResearch.DependentRead
open Tm Regular
open ContextStep (sh)
open NormalTelescope (applyConv)
open FreshApplied (Fresh)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p q s t : S} {A B T U V : Tm S}
  {u v a b c d f g h m r w x y z : Tm S} {σ : Nat → Tm S} {i j k l : Nat}

/-- Only the first comparison on the type can change the original
    formation premise. All the following ones already preserve sorts. -/
def Reply (P : Spec S) (e : S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∃ U V, Pass P e T U ∧ Steps P e Γ U V ∧ R P Γ m V

theorem Reply.finish (x : Reply P e Γ m T) : ∃ U, Red T U ∧ R P Γ m U := by
  obtain ⟨_, _, t, v, y⟩ := x
  obtain ⟨_, l, h⟩ := v.conv.join
  exact ⟨_, t.red.trans l, .reduce rfl y h⟩

theorem Reply.sort (x : Reply P e Γ m (Tm.sort s)) : R P Γ m (Tm.sort s) := by
  obtain ⟨_, h, y⟩ := x.finish
  rwa [h.fromSort] at y

theorem Reply.project (x : Reply P e Γ m T) (r : Red T U) : Reply P e Γ m U := by
  obtain ⟨_, _, t, v, y⟩ := x
  obtain ⟨_, a, b⟩ := t.project r
  obtain ⟨_, j, h⟩ := v.project b
  exact ⟨_, _, a, j, .reduce rfl y h⟩

theorem Reply.wk (x : Reply P e Γ m T) (r : R P Γ A (Tm.sort s)) :
    Reply P e (A :: Γ) (sh m) (sh T) := by
  obtain ⟨_, _, t, v, y⟩ := x
  exact ⟨_, _, t.ren _, v.up r, .wk y r⟩

theorem Reply.apply (x : Reply P e Γ f (pi A B))
    (y : Reply P e Γ b A) (t : Pass P e a b) :
    Reply P e Γ (app f b) (B.inst a) := by
  obtain ⟨_, _, j, l, g⟩ := x
  obtain ⟨_, _, k, z, h⟩ := y
  cases j with
  | pi r s =>
    have p := z.conv.symm.trans ((Conv.red k.red).symm.trans (.red r.red))
    obtain ⟨_, _, rfl, c, v⟩ := l.expose (Subject.sound h) p
    exact ⟨_, _, s.inst t, v, applyConv g h c⟩

theorem contract (w : Fresh P e) (u : Allows P e A)
    (x : R P Γ (app (lam A b) a) T) : Output P e Γ (b.inst a) T := by
  obtain ⟨_, _, t, y, g⟩ := Pair.appInv x
  obtain ⟨_, _, r, h, _⟩ := Repair.generation t
  obtain ⟨_, _, eq, l, j⟩ := r.pi_inv
  cases eq
  have d : Images P e (A :: Γ) Γ (single a) := by
    refine ⟨valid y, ?_⟩
    intro i U k
    rw [← inst]
    cases k with
    | zero =>
      rw [inst_ren_succ]
      exact u (σ := var) (by rw [sub_id]; exact .refl) y (.symm (.red l))
    | succ k => rw [inst_ren_succ]; exact ⟨_, .same, (valid y).vars k⟩
  obtain ⟨_, q, m⟩ := substitute w h d
  obtain ⟨_, v, z⟩ := q.project ((j.sub (single a)).trans g)
  exact ⟨_, v, .reduce rfl m z⟩

theorem Reply.beta (x : Reply P e Γ (app (lam A b) a) T) (w : Fresh P e)
    (u : Allows P e A) : Reply P e Γ (b.inst a) T := by
  obtain ⟨_, _, j, l, g⟩ := x
  obtain ⟨_, k, h⟩ := contract w u g
  exact ⟨_, _, j, l.snoc k, h⟩

end FrontierResearch.DependentRead
