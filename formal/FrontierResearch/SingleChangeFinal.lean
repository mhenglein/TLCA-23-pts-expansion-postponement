import FrontierResearch.SingleChangeSelector

namespace FrontierResearch.SingleChange
open Tm Regular
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p s t : S}
  {a b f m n T A B X E : Tm S}
  {σ : Nat → Tm S} {i j r : Nat}
  {k l : Nat → Bool} {d : Tm S}
open NormalTelescope (Rules)
open NormalTelescope (dummy system)
variable {h : Nat}
open NormalTelescope (ClosedSpecializes)
variable {n : Nat} {W Q : Tm S}
open NormalTelescope (dummySort)
open TwinStream (Head)
open NormalTelescope (closed closeProd)
variable {I J : Tm S}
open NormalTelescope (headFeed closeAbs)

theorem closedSpecializes (r : Rules P e) (t : ¬ Trial P e) : ClosedSpecializes P e := by
  intro Z E σ z x n d
  apply Classical.byContradiction
  intro h
  obtain ⟨I, i, p⟩ := NormalTelescope.expose r z x d
  have u := dummySort r x
  have y := z.valid.sorts r.ax
  have m := closeAbs r z u y
  have j := d.use (closeProd r z y) m
  have a := headFeed Z σ (dummy e E)
  rw [closed m, dummy, NormalTelescope.arrSub] at a
  exact t (trial r i j p.red a (lost h)
    (Γ := []) ⟨Z, dummy e E, σ, z, d, u, .pi .sort (n.ren _), .refl⟩)

theorem recover (r : Rules P e) (t : ¬ Trial P e) (x : R P Γ I (sort e))
    (w : R P Γ W (sort e)) (p : Red I J) (h : Head W (dummy e J)) :
    SomeSort P Γ J :=
  Classical.byContradiction fun n => t (trial r x w p h (lost n)
    (represents r (closedSpecializes r t) (packClosed r w)))

open ContextStep
open HeadCall (Recover)

/-- C068's direct-call construction, extracting only the sorted reduct
    of its tagged return, with no uniqueness condition on the result sort. -/
theorem reduceCall (r : Rules P e) (t : ¬ Trial P e)
    (k : R P Γ (var 0) (ContextInput.checker e A B))
    (d : R P (A :: Γ) b B) (w : R P Γ (pi A B) (sort p))
    (y : R P Γ a X) (l : Red A X) : Recover P Γ (b.inst a) := by
  obtain ⟨i, _, j, q⟩ := PairWitness.construction r.toRules k d w y l
  obtain ⟨_, _, f, v⟩ := recover r t i j q.red (.cons (PairWitness.root _ _ _ _) .nil)
  change Red (app (app (var 0) a) (b.inst a)) _ at f
  obtain ⟨_, _, rfl, _, m⟩ := ContextForce.rigid f
  obtain ⟨_, _, _, z, _⟩ := Pair.appInv v
  exact ⟨_, m, _, z⟩

theorem calls (r : Rules P e) (t : ¬ Trial P e) : HeadCall.Test P := by
  intro Γ A b a T d
  obtain ⟨_, _, f, y, _⟩ := Pair.appInv d
  obtain ⟨B, _, j, x, w⟩ := Repair.generation f
  obtain ⟨_, _, eq, l, _⟩ := j.pi_inv
  cases eq
  have v := ContextInput.prepare r.toRules w
  have k : R P (ContextInput.checker e A B :: Γ) (var 0)
      (ContextInput.checker e (sh A) (underOne B)) := .start v
  have z := reduceCall r t k (below x v) (.wk w v) (.wk y v) (l.ren Nat.succ)
  unfold underOne at z
  rw [← ren_inst] at z
  exact ContextForce.drop (valid w) z

theorem closedUniversal :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ Trial system none :=
  ⟨fun h => Classical.byContradiction fun t =>
    h (HeadCall.universal.mpr (NormalTelescope.pullBack (calls NormalTelescope.rules t))),
    fun d h => d.notEP (NormalTelescope.systemEP h)⟩

theorem closedSingle : (¬ EP Delay.P) ↔ Trial Delay.P () :=
  ⟨fun h => Classical.byContradiction fun t =>
    h (HeadCall.single.mpr (calls NormalTelescope.starRules t)), Trial.notEP⟩

end FrontierResearch.SingleChange
