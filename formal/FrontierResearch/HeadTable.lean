import FrontierResearch.HeadPair
import FrontierResearch.UniversalTest

namespace FrontierResearch.HeadTable
open Tm Guard FiniteTable Universal ProductHead
universe u
variable {S : Type u} {P : Spec S}

/-- The two output terms are chosen by the test. Both are clean because
    together they form a reduct of a term from the selected table. -/
theorem atTable (test : Test Ω) (t : Table Nat) : Test t.spec := by
  intro Γ f a T A B d r
  obtain ⟨X, Y, _, y, h⟩ := test (inject d) (reduces (tag t) r)
  have p := reduces (select t) y
  have k := translate (select t) (projectAx t) (projectRule t) h
  have v := congrFun (retraction t) (app f a)
  change changeSort (select t) (changeSort (tag t) (app f a)) = up (app f a) at v
  change Red (changeSort (select t) (changeSort (tag t) (app f a))) _ at p
  rw [v] at p
  rw [List.map_cons, List.map_map, retraction] at k
  have c := cleanRed p (cleanUp _)
  have old : Old (Γ.map up) := by
    intro z l
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp l
    exact cleanUp _
  have g := (reflectExtension 0 k (cons.mpr ⟨c.1, old⟩) c.2).2
  have b : back 0 ∘ up = id := funext (backUp (0 : Nat))
  rw [List.map_cons, List.map_map, b, List.map_id] at g
  have u : Red (back 0 (up (app f a))) (back 0 (changeSort (select t) (pi X Y))) :=
    reduces _ p
  rw [backUp] at u
  exact ⟨_, _, _, u, g⟩

/-- Decode just the context and starting subject exactly. The type and
    returned product components can be sent back by any rule map. -/
private theorem decodeTest {Z : Type} {Q : Spec Z}
    (h : Test Q) {Γ : List (Tm S)} {f a T A B : Tm S}
    (i : S → Z) (g : Z → S)
    (d : R Q (Γ.map (changeSort i)) (changeSort i (app f a)) (changeSort i T))
    (ax : ∀ {p q}, Q.ax p q → P.ax (g p) (g q))
    (rule : ∀ {p q s}, Q.rule p q s → P.rule (g p) (g q) (g s))
    (v : (Γ.map (changeSort i)).map (changeSort g) = Γ)
    (w : changeSort g (changeSort i (app f a)) = app f a)
    (r : Red (app f a) (pi A B)) :
    ∃ X Y U, Red (app f a) (pi X Y) ∧ R P (X :: Γ) Y U := by
  obtain ⟨_, _, _, l, k⟩ := h d (reduces i r)
  have y := translate g ax rule k
  rw [List.map_cons, v] at y
  have t := reduces g l
  change Red (changeSort g (changeSort i (app f a))) _ at t
  rw [w] at t
  exact ⟨_, _, _, t, y⟩

theorem finite (h : Test Ω) {n : Nat} (a : Table (Fin (n+1))) : Test a.spec := by
  intro Γ m b T A B d r
  let f := @Fin.val (n+1)
  let g : Nat → Fin (n+1) := fun i => if w : i < n+1 then ⟨i,w⟩ else 0
  have inv (s : Fin (n+1)) : g (f s) = s := by simp only [g, f, dif_pos s.isLt]
  have back (x : Tm (Fin (n+1))) := roundTrip (g := g) (f := f) x (fun s _ => inv s)
  have keep : In a a.spec := ⟨fun w => w, fun w => w⟩
  obtain ⟨x,y⟩ := decode (g := g) (f := f) keep (fun s _ => inv s)
  have v : changeSort g ∘ changeSort f = id := funext back
  exact decodeTest (atTable h _) f g (encode f d) x y
    (by rw [List.map_map, v, List.map_id]) (back _) r

theorem transfer [DecidableEq S] (h : Test Ω) : Test P := by
  intro Γ f a T A B d r
  obtain ⟨p, k⟩ := input d r
  obtain ⟨_, t, i, g, w, x, y, v, b⟩ := number p k (app f a)
  exact decodeTest (finite h t) i g w x y v b r

private theorem pair [DecidableEq S] (h : Test Ω) : Pair.Test P :=
  HeadPair.pair (transfer h) (HeadPair.moveBack (transfer h))

theorem sufficient [DecidableEq S] (h : Test Ω) : EP P :=
  PairTest.sufficient (pair h) (fun _ => pair h)

theorem fixed : EP Ω ↔ Test Ω :=
  ⟨fun ep => forget (necessary ep), sufficient⟩

theorem criterion : (∀ (S : Type u) (P : Spec S), EP P) ↔ Test Ω :=
  UniversalTest.criterion.trans (Erasing.criterion.symm.trans fixed)

theorem sortedCriterion : (∀ (S : Type u) (P : Spec S), EP P) ↔ Sorted Ω :=
  criterion.trans ⟨fun h => necessary (fixed.mpr h), forget⟩

end FrontierResearch.HeadTable
