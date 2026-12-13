import FrontierResearch.ConstantCall

namespace FrontierResearch.ConstantTable
open Tm Guard FiniteTable Universal ConstantCall
universe u
variable {S : Type u} {P : Spec S}

/-- Use C024's closed judgment with exactly the indicated contraction. -/
def ClosedTest : Prop :=
  ∀ {Γ s B b}, R Ω [] (Erasing.sample Γ (source s B b)) Erasing.e →
    R Ω [] (Erasing.sample Γ (target s B b)) Erasing.e

theorem closedStep (Γ : List (Tm Code)) (s : Code) (B b : Tm Code) :
    Erasing.One (Erasing.sample Γ (source s B b)) (Erasing.sample Γ (target s B b)) :=
  .arg (Erasing.move Γ (step s B b))

theorem necessary (h : EP Ω) : ClosedTest :=
  fun d => Erasing.criterion.mp h d (step _ _ _)

theorem openTest (h : ClosedTest) : Test Ω :=
  fun d => Erasing.unpack (h (Erasing.pack d))

theorem atTable (h : Test Ω) (a : Table Nat) : Test a.spec := by
  intro Γ s B b p d
  have k := inject d
  rw [mapSource] at k
  obtain ⟨_,v⟩ := h k
  rw [← mapTarget] at v
  exact ⟨_, (retrieve v).2⟩

theorem atFinite (h : Test Ω) {n : Nat} (a : Table (Fin (n+1))) : Test a.spec := by
  intro Γ s B b p d
  let f := @Fin.val (n+1)
  let g : Nat → Fin (n+1) := fun i => if w : i < n+1 then ⟨i,w⟩ else 0
  have inv (s : Fin (n+1)) : g (f s) = s := by simp only [g, f, dif_pos s.isLt]
  have back (x : Tm (Fin (n+1))) := roundTrip (g := g) (f := f) x (fun s _ => inv s)
  have keep : In a a.spec := ⟨fun w => w, fun w => w⟩
  obtain ⟨m,c⟩ := decode (g := g) (f := f) keep (fun s _ => inv s)
  have k := encode f d
  rw [mapSource] at k
  obtain ⟨_,u⟩ := atTable h _ k
  rw [← mapTarget] at u
  have y := translate g m c u
  have v : changeSort g ∘ changeSort f = id := funext back
  rw [List.map_map, v, List.map_id, back] at y
  exact ⟨_,y⟩

theorem reflectTest [DecidableEq S] (h : Test Ω) : Test P := by
  intro Γ s B b p d
  obtain ⟨_,a,f,g,k,m,c,v,z⟩ := number p d (target s B b)
  rw [mapSource] at k
  obtain ⟨_,u⟩ := atFinite h a k
  rw [← mapTarget] at u
  have y := translate g m c u
  rw [v,z] at y
  exact ⟨_,y⟩

theorem sufficient [DecidableEq S] (h : Test Ω) : EP P :=
  ConstantCall.sufficient (fun _ => reflectTest h)

theorem fixed : EP Ω ↔ Test Ω := ⟨ConstantCall.necessary, sufficient⟩

theorem closed : EP Ω ↔ ClosedTest :=
  ⟨necessary, fun h => sufficient (openTest h)⟩

theorem criterion : (∀ (S : Type u) (P : Spec S), EP P) ↔ ClosedTest :=
  UniversalTest.criterion.trans (Erasing.criterion.symm.trans closed)

theorem openCriterion : (∀ (S : Type u) (P : Spec S), EP P) ↔ Test Ω :=
  criterion.trans (closed.symm.trans fixed)

theorem root : EP Ω ↔ RootTest Ω :=
  ⟨rootNecessary, fun h => fixed.mpr (ofRoot h)⟩

theorem rootCriterion : (∀ (S : Type u) (P : Spec S), EP P) ↔ RootTest Ω :=
  openCriterion.trans (fixed.symm.trans root)

end FrontierResearch.ConstantTable
