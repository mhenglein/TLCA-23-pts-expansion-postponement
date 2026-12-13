import FrontierResearch.ConflictList

namespace FrontierResearch.LocalSign
open Alternating Interval RuleColour RuleRoute Barrier FiniteTable
universe u
variable {S : Type u} {P : Spec S} {B : Bounds P} {x y : Node S} {s : S} {b : Bool}

/-- A colour is needed only at a reachable gap. -/
def Painted (B : Bounds P) (s : S) (b : Bool) : Pool S := fun x =>
  Gap B x ∧ ∃ t, AtSort P x.ctx x.type t ∧ Path P s t b

theorem flip (a : Painted B s b x) (e : Edge B x y) : Painted B s (!b) y := by
  obtain ⟨_, _, u, w⟩ := a
  obtain ⟨t, k, v⟩ := follow e u
  have eq : (!b) = (b ^^ true) := by cases b <;> rfl
  exact ⟨(ends e).2, t, k, eq.symm ▸ w.append v⟩

theorem excludeAt (ok : ¬ Path P s s true) (min : Bottom P (Live B) s) (t : Tight B) : ¬ Live B s := by
  rintro ⟨x, z, a⟩
  apply Directed.narrow t (Painted B s false) (Painted B s true)
    (fun _ p => p.1) (fun _ p => p.1) _ (fun _ _ h e => flip h e)
    (fun _ _ h e => flip h e) (x := x) ⟨z, s, a, .nil⟩
  rintro y ⟨g, p, i, l⟩ ⟨_, q, j, r⟩
  exact ConflictList.conflictAt ok min t g i j l r

theorem table {T : Table S} (ok : Signed T.spec) : EP T.spec := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨B, t⟩ := tight T.spec
  obtain ⟨x, z⟩ := nonempty bad B
  obtain ⟨s, h⟩ := (t.exactly.2 z.1).2.1
  have a : Live B s := ⟨x, z, _, .red .refl, h⟩
  obtain ⟨_, u, m⟩ := RuleRoute.choose T a
  exact excludeAt (ok _) m t u

theorem exclude (ok : Signed P) (min : Bottom P (Live B) s) (t : Tight B) : ¬ Live B s :=
  excludeAt (ok s) min t

end FrontierResearch.LocalSign
