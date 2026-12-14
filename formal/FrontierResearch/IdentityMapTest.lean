import FrontierResearch.IdentityMapFrame

namespace FrontierResearch.IdentityMap
open Tm Regular ContextStep SortWitness
open HeadCall (CanType)
open SortArgument (five)
open PairWitness (box hide root)
open Universal (Ω)
universe u v
variable {S : Type u} {P : Spec S} {e : S} {Γ : List (Tm S)}
  {I J V W A b a : Tm S}

/-- The old body cannot be typed. After specializing F, the new
    domain exposes a product even before the original argument is used. -/
theorem after (ax : P.ax e e) (rule : P.rule e e e)
    (i : R P Γ I (sort e)) (w : R P Γ W (sort e)) :
    CanType P (sh (image e (box e I)) :: image e W :: Γ) (five e) := by
  have u := (formed ax rule w).2
  have z := Has.wk i u
  have s := (valid i).sorts ax
  have p : R P Γ (box e I) (sort e) := .prod s (.wk i s) rule
  have x := Has.wk (formed ax rule p).2 u
  have l : Red (image e (box e I)) (box e I) := .beta (b := var 0)
  have t := (valid (Has.start x)).sorts ax
  have f := Has.reduce rfl (.start x) ((l.ren Nat.succ).ren Nat.succ)
  have fn : R P (sh (image e (box e I)) :: image e W :: Γ) (var 0)
      (pi (sort e) (sh (sh (sh I)))) := by
    simp only [box,PairWitness.up,sh,ren,ren_ren] at f ⊢
    exact f
  have m := Has.app fn t
  rw [inst_ren_succ] at m
  have y := Has.wk z x
  exact ⟨_,.abs (.wk m t) (.prod t (.wk y t) rule)⟩

/-- Extract before changing the context. Even an R typing of W itself
    would not let us replace a declaration by its reduct without proof. -/
theorem small (r : ContextInput.Rules P e)
    (same : ∀ {q}, SortPaths.Joint P q e → q = e)
    (h : Test P e) : SortArgument.Small P e := by
  intro Γ A b a I w i p
  have s := (valid i).sorts r.ax
  have v : R P Γ (box e I) (sort e) := .prod s (.wk i s) (r.rule _)
  obtain ⟨u,n,c⟩ := source r.ax (r.rule _) v w (PairWitness.join _ _ p.red)
  obtain ⟨_,d⟩ := after r.ax (r.rule _) i w
  rw [← acts] at d
  obtain ⟨_,l,g⟩ := h u n ⟨_,c⟩ (exactMap r.ax (r.rule _) w) d
  cases SortArgument.fixed l
  have j := PairWitness.root e A b a
  obtain ⟨_,k,_,z⟩ := SortArgument.extract r (formed r.ax (r.rule _) w).2
    (.cons (.root (b := var 0)) (.cons j .nil)) g
  have q := p.red.trans k
  have y := Subject.reduction (Subject.sound i) q
  obtain ⟨_,t⟩ := ProductHead.someSort z y
  cases same (SortPaths.joint (Subject.sound t) y (.red .refl))
  have m := SortArgument.applyAtSort r w j.red
  unfold PairWitness.up at m
  rw [inst_ren_succ] at m
  have f := (valid m).sorts r.ax
  exact ⟨_,.abs (.wk (.reduce rfl m (k.ren Nat.succ)) f)
    (.prod f (.wk (.wk t w) f) (r.rule _))⟩

theorem universal : (∀ (I : Type v) (P : Spec I), EP P) ↔ Test Ω none := by
  have r := ContextForce.rules
  refine ⟨fun h => restrict (necessary r.ax (r.rule _)
    (HeadCall.fixed.mpr (HeadCall.universal.mp h))),?_⟩
  exact fun h => SortArgument.smallCriterion.mpr (small r
    (fun j => (DisjointProduct.same j).mpr rfl) h)

theorem single : EP Delay.P ↔ Test Delay.P () :=
  ⟨fun h => restrict (necessary trivial trivial h),fun h => SortArgument.singleSmall.mpr
    (small ⟨trivial,fun _ => trivial⟩ (fun _ => rfl) h)⟩

theorem universalMaps : (∀ (I : Type v) (P : Spec I), EP P) ↔ AllMaps Ω none :=
  ⟨fun h => necessary ContextForce.rules.ax (ContextForce.rules.rule _)
    (HeadCall.fixed.mpr (HeadCall.universal.mp h)),fun h => universal.mpr (restrict h)⟩

theorem singleMaps : EP Delay.P ↔ AllMaps Delay.P () :=
  ⟨necessary trivial trivial,fun h => single.mpr (restrict h)⟩

end FrontierResearch.IdentityMap
