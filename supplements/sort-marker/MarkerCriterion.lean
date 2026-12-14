import MarkerExact

namespace FrontierResearch.SortMarker
open Tm Regular Uniqueness OneEntry OneEntry.Label
open OneEntry.Identity (Q Rules Answer)
open ExtraArgument.Fixed (q NF)
open Guard (Clean Old changeSort back)

universe u

/-- No typing requirement on the intermediate expression. -/
def Two (H : Spec L) :=
  ∀ ⦃w v⦄, WeakHead.Step w v → WeakHead.Step v tag →
    R H [] w tag → D H [] w bTerm → R H [] w bTerm

def Test := ∀ ⦃X : OneEntry.Term⦄, R Q [] X (sort a) →
    D M [] (probe X) bTerm → R M [] (probe X) bTerm

/-- Same subject, same context, two literal sorts. -/
def Switch {I : Type u} (H : Spec I) :=
  ∀ ⦃Γ m p t⦄, R H Γ m (sort p) → D H Γ m (sort t) → R H Γ m (sort t)

theorem byEP {I : Type u} {H : Spec I} (ep : EP H) : Switch H :=
  fun _ _ _ _ _ h => Repair.exactSort (Repair.drop (ep _ _ _ h))

theorem twoOfSwitch (s : Switch M) : Two M := fun _ _ _ _ x y => s x y

theorem testOfTwo (g : Two M) : Test := by
  intro X u d
  exact g (stops _ _).1 (stops _ _).2 (initial u) d

theorem restrict (h : Test) : OneEntry.Identity.Restricted := by
  intro A B C W s _
  have u := Identity.extend s.first
  have y := Identity.extend s.second
  have z := (pointwise u).mp (h u (requested u y s.conv))
  exact ⟨_, .refl, Identity.restore u z⟩

theorem small (h : ∀ (I : Type u) (H : Spec I), EP H) : EP M :=
  HeadCall.universal.{0}.mpr (HeadCall.universal.mp h) _ _

theorem criterion : (∀ (I : Type u) (H : Spec I), EP H) ↔ Test :=
  ⟨fun ep => testOfTwo (twoOfSwitch (byEP (small ep))),
   fun h => Identity.restrictedCriterion.mpr (restrict h)⟩

theorem twoCriterion : (∀ (I : Type u) (H : Spec I), EP H) ↔ Two M :=
  ⟨fun ep => twoOfSwitch (byEP (small ep)), fun g => criterion.mpr (testOfTwo g)⟩

theorem fixed : (∀ (I : Type u) (H : Spec I), EP H) ↔ Switch M :=
  ⟨fun ep => byEP (small ep), fun s => twoCriterion.mpr (twoOfSwitch s)⟩

/-- The language of the unrestricted same-subject test can be kept
    in the small universe even when the EP goal is in a higher one. -/
theorem universal : (∀ (I : Type u) (H : Spec I), EP H) ↔
    ∀ (I : Type) (H : Spec I), Switch H :=
  ⟨fun ep _ _ => byEP (HeadCall.universal.{0}.mpr (HeadCall.universal.mp ep) _ _),
    fun h => fixed.mpr (h _ _)⟩

end FrontierResearch.SortMarker
