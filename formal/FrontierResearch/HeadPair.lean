import FrontierResearch.ProductHead
import FrontierResearch.Thin
import FrontierResearch.PairTest

namespace FrontierResearch.HeadPair
open Tm Regular Uniqueness ProductHead Guard
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {W X T A B : Tm S}

/-- A single extra sort suffices to ask for the new binder.
    Reflection is used on a reduct, not on the wrapper. -/
def extra (P : Spec S) := extendBy P (fun _ => False) (fun _ => True)

private theorem embedExtra (d : R P Γ W T) :
    R (extra P) (Γ.map up) (up W) (up T) :=
  FiniteTable.translate some (fun h => h) (fun h => h) d

theorem returnOld {left right : S → Prop} {Y : Tm (Option S)} {s : Option S} (p : S)
    (r : Red (up W) Y) (g : R (extendBy P left right) (Γ.map up) Y (sort s)) :
    Red W (back p Y) ∧ R P Γ (back p Y) (sort (s.getD p)) := by
  have v : Old (Γ.map up) := by
    intro y h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    exact cleanUp _
  obtain ⟨_, d⟩ := reflectExtension p g v (cleanRed r (cleanUp _))
  have f : back p ∘ up = id := funext (backUp p)
  rw [List.map_map, f, List.map_id] at d
  have t : Red (back p (up W)) (back p Y) := reduces _ r
  rw [backUp] at t
  exact ⟨t, d⟩

theorem moveBack (test : Test (extra P)) : Move P := by
  intro Γ A B X p q s a b x c
  have k : Move (extra P) := move test (e := none) trivial (by intro i; cases i <;> trivial)
  obtain ⟨_, _, r, d⟩ := k (embedExtra a) (embedExtra b) (embedExtra x) (converts some c)
  obtain ⟨l, g⟩ := returnOld (P := P) (Γ := X :: Γ) p r d
  exact ⟨_, _, l, g⟩

private def twice (W : Tm S) := (W.ren Nat.succ).ren Nat.succ
private def twiceBody (B : Tm S) := (B.ren (under Nat.succ)).ren (under Nat.succ)

private theorem undo (B : Tm S) : (twiceBody B).inst (var 1) = B.ren Nat.succ := by
  unfold twiceBody inst
  rw [sub_ren, sub_ren, ren_as_sub B Nat.succ]
  apply congrArg (fun σ => B.sub σ)
  funext i
  cases i <;> rfl

private theorem down (r : Red (twice W) T) :
    Red W ((T.ren Nat.pred).ren Nat.pred) := by
  have h := (r.ren Nat.pred).ren Nat.pred
  unfold twice at h
  rwa [Thin.lower, Thin.lower] at h

private theorem original (d : R P (W.ren Nat.succ :: X :: Γ)
    (app (var 0) (var 1)) T) : ∃ A B, Red W (pi A B) ∧ Red X A := by
  obtain ⟨_, _, f, a, _⟩ := Pair.appInv d
  have g := down (W := W) (Pair.varInv f .zero)
  have k := down (W := X) (Pair.varInv a (.succ .zero))
  exact ⟨_, _, g, k⟩

/-- After changing the binder, reduce the codomain on the function's
    assigned product and join just its domain with the argument type. -/
theorem pair (test : Test P) (change : Move P) : Pair.Test P := by
  intro Γ W X T p q w x d
  obtain ⟨_, _, e, u⟩ := original d
  obtain ⟨A, B, _, r, b⟩ := exposure test w e
  obtain ⟨_, a⟩ := previous b
  have c : Conv A X := (piParts ((Conv.red r).symm.trans (.red e))).1.trans (Conv.red u).symm
  obtain ⟨C, s, j, z⟩ := change a b x c
  obtain ⟨_, l, k⟩ := c.join
  have f : R P (W.ren Nat.succ :: X :: Γ) (var 0) (twice W) := .start (.wk w x)
  have t : R P (W.ren Nat.succ :: X :: Γ) (var 1) (twice X) := .wk (.start x) (.wk w x)
  have v := r.trans (.pi l j)
  have h := Has.app (B := twiceBody C)
    (.reduce rfl f ((v.ren Nat.succ).ren Nat.succ))
    (.reduce rfl t ((k.ren Nat.succ).ren Nat.succ))
  rw [undo] at h
  exact ⟨_, s, h, .wk z (.wk w x)⟩

theorem enough (h : ∀ (Z : Type u) (Q : Spec Z), Test Q) : EP P :=
  PairTest.criterion.mpr (fun _ q => pair (h _ q) (moveBack (h _ (extra q)))) _ P

theorem criterion :
    (∀ (S : Type u) (P : Spec S), EP P) ↔ (∀ (S : Type u) (P : Spec S), Test P) :=
  ⟨fun ep _ q => forget (necessary (ep _ q)), fun h _ _ => enough h⟩

theorem sortedCriterion :
    (∀ (S : Type u) (P : Spec S), EP P) ↔ (∀ (S : Type u) (P : Spec S), Sorted P) :=
  ⟨fun ep _ q => necessary (ep _ q), fun h _ _ => enough (fun _ P => forget (h _ P))⟩

/-- No extension is needed for the one-sort system. -/
theorem single : EP Delay.P ↔ Test Delay.P :=
  ⟨fun ep => forget (necessary ep), fun h => (Companion.functional Reflection.oneSort.1).mpr
    (pair h (move h (e := ()) trivial (fun _ => trivial)))⟩

end FrontierResearch.HeadPair
