import FrontierResearch.NormalPair

namespace FrontierResearch.NormalPair
open Tm Regular ContextStep
open HeadCall (CanType)
open SortArgument (call five)
open NormalIdentity (family checker)
open Universal (Ω)
open PairWitness (nodes ctx)
open Erasing (One)
universe u v
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e : S}
  {A U V W T I J m a b : Tm S}

/-- Any type of the output will do, even one not known to be a sort. -/
def Test (P : Spec S) (e : S) :=
  ∀ {Γ V W}, Input P e Γ V W → CanType P (ctx Γ (fn e V) W) (output e)

theorem ofEP (ep : EP P) : Test P e := by
  intro Γ V W d
  obtain ⟨_,h⟩ := Pair.appSort ((assignment d).mpr rfl)
  exact ⟨_,Repair.exactSort (Repair.drop (ep _ _ _ h))⟩

/-- Remove k across the dependent context extension by g. Here k
    has an explicit inhabitant, the constant function returning e. -/
theorem discard (r : ContextInput.Rules P e) (i : R P Γ I (sort e))
    (w : R P Γ W (sort e))
    (t : CanType P (sh W :: checker e I :: Γ) (five e)) :
    CanType P (W :: Γ) (five e) := by
  have s := (valid i).sorts r.ax
  have v := Has.prod s (.wk i s) (r.rule _)
  have k := Has.prod v (.wk s v) (r.rule _)
  have a : R P Γ (lam (family e I) (sort e)) (checker e I) := .abs (.wk s v) k
  let u := lam (family e I) (sort e)
  have j : MapTo P .only (checker e I :: Γ) Γ (single u) := by
    refine ⟨valid a,?_⟩
    intro n X g
    cases g with
    | zero => rw [← Tm.inst, inst_ren_succ]; exact a
    | succ h => rw [← Tm.inst, inst_ren_succ]; exact (valid a).vars h
  have b : R P Γ ((sh W).sub (single u)) (sort e) := by
    rw [← Tm.inst, inst_ren_succ]; exact w
  obtain ⟨_,h⟩ := t
  have y := transport h (extend j b)
  rw [← Tm.inst,inst_ren_succ] at y
  exact ⟨_,y⟩

theorem small (r : ContextInput.Rules P e) (t : Test P e) : SortArgument.Small P e := by
  intro Γ A b a I w i y
  have d := prepare r i w y
  obtain ⟨_,h⟩ := t d
  obtain ⟨_,l,_,z⟩ := ContextForce.drop ((valid d.argument).extend d.argument)
    (W := sh (fn e (sh (family e I)))) (m := body e) ⟨_,.refl,_,h⟩
  cases normal (i := 1) (j := 1) l
  obtain ⟨_,_,_,x,_⟩ := Pair.appInv z
  exact discard r i w ⟨_,x⟩

theorem universal : (∀ (I : Type v) (H : Spec I), EP H) ↔ Test Ω none :=
  ⟨fun h => ofEP (HeadCall.fixed.mpr (HeadCall.universal.mp h)),
    fun t => SortArgument.smallCriterion.mpr (small ContextForce.rules t)⟩

theorem single : EP Delay.P ↔ Test Delay.P () :=
  ⟨ofEP,fun t => SortArgument.singleSmall.mpr (small ⟨trivial,fun _ => trivial⟩ t)⟩

theorem shorter {f a : Tm S} (c : Uniqueness.Reforms P) (d : R P Γ (app f a) T)
    (n : nodes T < 7) : ∃ s, R P Γ T (sort s) := by
  obtain ⟨_,h⟩ := Pair.appSort d
  exact ⟨_,NormalIdentity.shorter c (valid d) h n⟩

/-- The output is the sole possible assignment. In the one-sort case
    the previous theorem rules out every smaller assignment. -/
theorem sharp : ¬ EP Delay.P ↔
    ∃ Γ V W, Input Delay.P () Γ V W ∧
      (∀ T, R Delay.P (ctx Γ (fn () V) W) PairWitness.call T ↔ T = output ()) ∧
      ¬ CanType Delay.P (ctx Γ (fn () V) W) (output ()) := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    apply bad
    apply single.mpr
    intro Γ V W d
    apply Classical.byContradiction
    exact fun n => no ⟨Γ,V,W,d,fun _ => assignment d,n⟩
  · rintro ⟨_,_,_,d,_,n⟩ ep
    exact n (ofEP ep d)

end FrontierResearch.NormalPair
