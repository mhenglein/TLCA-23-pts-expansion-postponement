import FrontierResearch.DeferredSortTest

namespace FrontierResearch.NormalIdentity
open Tm Regular ContextStep
open HeadCall (CanType)
open SortArgument (call five)
open Universal (Ω)
open PairWitness (nodes)
universe u v
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e : S}
  {I J U V T m : Tm S}

/-- The context ends in g, k. The binder d in k (λd:e. g e) is unused. -/
def seven (e : S) := app (var 0) (sh (five e))

def wrap (I m : Tm S) := app (lam I (var 0)) m

/-- I is written in the prefix through g, before k and d. -/
def before (e : S) (I : Tm S) :=
  app (var 0) (sh (lam (sort e) (sh (wrap I (call e)))))

def family (e : S) (I : Tm S) := pi (sort e) (sh I)
def checker (e : S) (I : Tm S) := pi (family e I) (sort e)

theorem step (e : S) (I : Tm S) : Erasing.One (before e I) (seven e) :=
  .arg (.body (.beta (b := var 0) (a := app (var 2) (sort e))))

theorem count (e : S) : nodes (seven e) = 7 := rfl

theorem fixed (r : Red (seven e) U) : U = seven e := by
  obtain ⟨_,rfl,w⟩ := ContextForce.spine r
  obtain ⟨_,_,rfl,x,y⟩ := Root.fromLam w
  obtain ⟨_,rfl,z⟩ := ContextForce.spine y
  cases x.fromSort
  cases z.fromSort
  rfl

theorem identity (r : ContextInput.Rules P e) (i : R P Γ I (sort e))
    (d : R P Γ m J) (c : Red I J) : R P Γ (wrap I m) I := by
  have f := Has.abs (Has.start i) (.prod i (.wk i i) (r.rule _))
  have a := Has.app (.reduce rfl f (.pi c .refl)) d
  rw [inst_ren_succ] at a
  exact a

theorem prepare (r : ContextInput.Rules P e) (i : R P Γ I (sort e))
    (d : R P Γ (call e) J) (c : Red I J) :
    R P (checker e I :: Γ) (before e I) (sort e) := by
  have a := identity r i d c
  have s := (valid i).sorts r.ax
  have p := Has.prod s (.wk i s) (r.rule _)
  have l := Has.abs (.wk a s) p
  have k := Has.prod p (.wk s p) (r.rule _)
  exact .app (B := sort e) (.start k) (.wk l k)

/-- Require some typing after the displayed contraction. Nothing
    about the declarations of k and g occurs in this test. -/
def Test (P : Spec S) (e : S) :=
  ∀ {Γ I}, R P Γ (before e I) (sort e) → CanType P Γ (seven e)

theorem ofEP (ep : EP P) : Test P e := by
  intro Γ I d
  have h := Subject.reduction (Subject.sound d) (step e I).red
  exact ⟨_,Repair.exactSort (Repair.drop (ep _ _ _ h))⟩

theorem remove (v : Valid P .only Γ) (t : CanType P (T :: Γ) (seven e)) :
    CanType P Γ (five e) := by
  obtain ⟨_,u⟩ := t
  obtain ⟨_,_,_,g,_⟩ := Pair.appInv u
  obtain ⟨_,r,_,z⟩ := ContextForce.drop v (W := T) (m := five e) ⟨_,.refl,_,g⟩
  cases SortArgument.fixed r
  exact ⟨_,z⟩

theorem small (r : ContextInput.Rules P e) (t : Test P e) : SortArgument.Small P e := by
  intro Γ A b a I w i y
  have v := SortArgument.applyAtSort r w (PairWitness.root _ _ _ _).red
  unfold PairWitness.up at v
  rw [inst_ren_succ] at v
  exact remove (valid v) (t (prepare r (.wk i w) v (y.red.ren Nat.succ)))

theorem universal : (∀ (I : Type v) (H : Spec I), EP H) ↔ Test Ω none := by
  refine ⟨fun h => ofEP (HeadCall.fixed.mpr ?_),fun t =>
    SortArgument.smallCriterion.mpr (small ContextForce.rules t)⟩
  exact HeadCall.universal.mp h

theorem single : EP Delay.P ↔ Test Delay.P () :=
  ⟨ofEP,fun t => SortArgument.singleSmall.mpr
    (small ⟨trivial,fun _ => trivial⟩ t)⟩

end FrontierResearch.NormalIdentity
