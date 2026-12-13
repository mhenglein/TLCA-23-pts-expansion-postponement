import FrontierResearch.SameSubjectTest

/-! The common reduct only needs to be typable at some type. There
    is no demand on the intermediate subjects of the raw reductions. -/
namespace FrontierResearch.OneEntry.Same
open Tm Label Regular
open Identity (Q)
open HeadCall (CanType)
universe u

def Meet {I : Type u} (H : Spec I) (X Y : Tm I) :=
  ∃ Z, Red X Z ∧ Red Y Z ∧ CanType H [] Z

def ClosedPairs {I : Type u} (H : Spec I) :=
  ∀ {X Y}, CanType H [] X → CanType H [] Y → Conv X Y → Meet H X Y

def Different := ∀ {A B C W}, Square A B C W →
  (¬ Red (pi A B) (pi A C)) → (¬ Red (pi A C) (pi A B)) →
  Meet Q (pi A B) (pi A C)

variable {A B C W X Y : Term}

theorem common {I : Type u} {H : Spec I} (ep : EP H) : ClosedPairs H := by
  rintro X Y ⟨_,h⟩ _ d
  obtain ⟨_,l,r⟩ := d.join
  obtain ⟨_,_,z⟩ := Repair.drop (ep _ _ _ (Subject.reduction (Subject.sound h) l))
  exact ⟨_,l,r,_,z⟩

theorem restrict (c : ClosedPairs Q) : Different := by
  intro A B C W d _ _
  exact c ⟨_,Identity.extend d.first⟩ ⟨_,Identity.extend d.second⟩ d.conv

theorem sufficient (c : Different) : Identity.Restricted := by
  intro A B C W d f
  have y := Identity.extend d.second
  refine ⟨_,.refl,?_⟩
  by_cases l : Red (pi A B) (pi A C)
  · exact Identity.forward f l
  by_cases r : Red (pi A C) (pi A B)
  · exact (reverse f y r).2
  obtain ⟨_,p,q,_,k⟩ := c d l r
  exact (Identity.exactOnCall f).mp ⟨_,p,below k y q⟩

theorem differentCriterion : (∀ (I : Type u) (H : Spec I), EP H) ↔ Different := by
  refine ⟨?_,fun c => Identity.restrictedCriterion.mpr (sufficient c)⟩
  intro ep
  have e := HeadCall.universal.{0}.mpr (HeadCall.universal.mp ep)
  intro A B C W d l r
  exact restrict (common (e _ Q)) d l r

theorem fixedCriterion : (∀ (I : Type u) (H : Spec I), EP H) ↔ ClosedPairs Q := by
  refine ⟨?_,fun c => differentCriterion.mpr (restrict c)⟩
  intro ep
  have e := HeadCall.universal.{0}.mpr (HeadCall.universal.mp ep)
  intro X Y x y l
  exact common (e _ Q) x y l

theorem criterion : (∀ (I : Type u) (H : Spec I), EP H) ↔
    ∀ (I : Type u) (H : Spec I), ClosedPairs H := by
  refine ⟨fun ep _ _ => common (ep _ _),?_⟩
  intro c
  apply fixedCriterion.mpr
  rintro X Y ⟨_,x⟩ ⟨_,y⟩ h
  let L : Spec (ULift.{u} Label) :=
    ⟨fun s t => Q.ax s.down t.down,fun s t p => Q.rule s.down t.down p.down⟩
  let f := @ULift.up.{u,0} Label
  let g := @ULift.down.{u,0} Label
  have v := FiniteTable.translate (Q := L) f (fun r => r) (fun r => r) x
  have w := FiniteTable.translate (Q := L) f (fun r => r) (fun r => r) y
  obtain ⟨_,k,l,_,d⟩ := c _ L ⟨_,v⟩ ⟨_,w⟩ (Guard.converts f h)
  have i := Guard.reduces g k
  have j := Guard.reduces g l
  rw [FiniteTable.roundTrip (g := g) (f := f) X (fun _ _ => rfl)] at i
  rw [FiniteTable.roundTrip (g := g) (f := f) Y (fun _ _ => rfl)] at j
  exact ⟨_,i,j,_,FiniteTable.translate (Q := Q) g (fun r => r) (fun r => r) d⟩

end FrontierResearch.OneEntry.Same
