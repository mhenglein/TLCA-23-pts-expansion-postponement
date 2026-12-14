import FrontierResearch.ResidualCallLate

namespace FrontierResearch.ResidualCall
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {q s t : S} {A B C T U V : Tm S}
  {u a b c d g h r x y z : Tm S} {k l : Nat} {H : Source S}

theorem noDefeat (h : EP P) : ¬ Defeat P Γ T U := by
  rintro ⟨_, _, _, _, _, x, l, k⟩
  exact k _ .refl (Repair.exactSort (Repair.drop (h _ _ _ (Subject.reduction (Subject.sound x) l))))

theorem complete (h : EP P) (c : Conv T U) : Fits P Γ T U :=
  ⟨c, fun b => noDefeat h (b.defeat c)⟩

theorem exactReturns (h : EP P) : Returns P H := by
  intro Γ A b a T _ x
  obtain ⟨_, g, y⟩ := Repair.drop (h _ _ _ (Subject.reduction (Subject.sound x) .beta))
  exact ⟨_, complete h (.red g), y⟩

/-- Any R assignment below a sorted domain may be used, provided
    *some* assignment of the same actual answers the comparison. -/
def SupplyTest (P : Spec S) :=
  ∀ {Γ A V a s}, R P Γ A (sort s) → Red A V → R P Γ a V → Answer P Γ a A

theorem criterion (P : Spec S) : EP P ↔ SupplyTest P := by
  constructor
  · intro h Γ A V a s _ r x
    exact ⟨_, complete h (.red r), x⟩
  · intro h
    apply Repair.criterion.mpr
    intro Γ A b B C s _ _ y d z
    obtain ⟨_, _, x, u, rule⟩ := Pair.form z
    obtain ⟨_, g, l⟩ := h u d y
    obtain ⟨_, r, t, q⟩ := g.test u
    exact ⟨_, _, q.conv, .reduce rfl l r, .prod x t rule⟩

theorem convertible (P : Spec S) : EP P ↔ ∀ {Γ T U}, Conv T U → Fits P Γ T U :=
  ⟨fun h _ _ _ c => complete h c,
    fun k => (criterion P).mpr fun _ r x => ⟨_, k (.red r), x⟩⟩

theorem obstruction (P : Spec S) : ¬ EP P ↔ ∃ Γ T U, Conv T U ∧ Block P Γ T U := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro k
    exact h ((convertible P).mpr fun {_ _ _} c => ⟨c, fun b => k ⟨_, _, _, c, b⟩⟩)
  · rintro ⟨_, _, _, c, b⟩ h
    exact (complete h c).win b

end FrontierResearch.ResidualCall
