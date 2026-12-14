import FrontierResearch.SortArgumentProduct

namespace FrontierResearch.SortArgument
open Tm Regular ContextStep TwinStream
open HeadCall (CanType Recover)
open PairWitness (box hide)
open Universal (Ω Code)
universe u v
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {W X Y A B D V Z b a T : Tm S} {e p : S}

/-- The declaration itself is a single root call. Its exposed
    codomain already has a one-step predecessor of sort e. -/
def Small (P : Spec S) (e : S) :=
  ∀ {Γ A b a I}, R P Γ (hide e A b a) (sort e) →
    R P Γ I (sort e) → Erasing.One I (b.inst a) →
    CanType P (hide e A b a :: Γ) (five e)

theorem restrict (r : ContextInput.Rules P e) (t : Test P e) : Small P e := by
  intro Γ A b a I w _ _
  exact t w ⟨_,applyAtSort r w (PairWitness.root e A b a).red⟩

private theorem reduceCall (r : ContextInput.Rules P e) (t : Small P e)
    (k : R P Γ (var 0) (ContextInput.checker e A B))
    (d : R P (A :: Γ) b B) (w : R P Γ (pi A B) (sort p))
    (y : R P Γ a X) (l : Red A X) : Recover P Γ (b.inst a) := by
  obtain ⟨i,_,j,q⟩ := PairWitness.construction r k d w y l
  have u := t j i q
  obtain ⟨_,f,_,v⟩ := extract r j (.cons (PairWitness.root _ _ _ _) .nil) u
  change Red (app (app (var 0) a) (b.inst a)) _ at f
  obtain ⟨_,_,rfl,_,m⟩ := ContextForce.rigid f
  obtain ⟨_,_,_,z,_⟩ := Pair.appInv v
  exact ⟨_,m,_,z⟩

/-- No new sorts, axioms or rules are added to P here. -/
theorem calls (r : ContextInput.Rules P e) (t : Small P e) : HeadCall.Test P := by
  intro Γ A b a T d
  obtain ⟨_,_,f,y,_⟩ := Pair.appInv d
  obtain ⟨B,_,j,x,w⟩ := Repair.generation f
  obtain ⟨_,_,eq,l,_⟩ := j.pi_inv
  cases eq
  have v := ContextInput.prepare r w
  have k : R P (ContextInput.checker e A B :: Γ) (var 0)
      (ContextInput.checker e (sh A) (underOne B)) := .start v
  have z := reduceCall r t k (below x v) (.wk w v) (.wk y v) (l.ren Nat.succ)
  unfold underOne at z
  rw [← ren_inst] at z
  exact ContextForce.drop (valid w) z

theorem criterion : (∀ (I : Type v) (H : Spec I), EP H) ↔ Test Ω none := by
  rw [HeadCall.universal]
  exact ⟨fun h => necessary ContextForce.rules (by rintro (_|_) a; rfl; cases a)
    (fun j => (DisjointProduct.ruleFresh j).mpr rfl) (HeadCall.fixed.mpr h),
    fun t => calls ContextForce.rules (restrict ContextForce.rules t)⟩

theorem smallCriterion : (∀ (I : Type v) (H : Spec I), EP H) ↔ Small Ω none :=
  ⟨fun h => restrict ContextForce.rules (criterion.mp h),
   fun t => HeadCall.universal.mpr (calls ContextForce.rules t)⟩

theorem single : EP Delay.P ↔ Test Delay.P () := by
  have r : ContextInput.Rules Delay.P () := ⟨trivial,fun _ => trivial⟩
  exact ⟨necessary r (fun _ => rfl) (fun _ => rfl),
    fun t => HeadCall.single.mpr (calls r (restrict r t))⟩

theorem singleSmall : EP Delay.P ↔ Small Delay.P () := by
  have r : ContextInput.Rules Delay.P () := ⟨trivial,fun _ => trivial⟩
  exact ⟨fun ep => restrict r (single.mp ep),fun t => HeadCall.single.mpr (calls r t)⟩

end FrontierResearch.SortArgument
