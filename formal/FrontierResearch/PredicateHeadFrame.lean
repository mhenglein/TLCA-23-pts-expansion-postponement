import FrontierResearch.PredicateHeadTop

namespace FrontierResearch.PredicateHead
open Tm Regular
open HeadCall (Recover)
open Uniqueness (piParts)
open PredicateBinder (applyTo base predicate)
universe u
variable {S : Type u} {P : Spec S} {e p q s t : S} {A X Y T F G : Tm S}
  {u v a b c d f g h m r w x y : Tm S} {j k l : Nat}

theorem stays (h : Red (predicate e X F a) m) :
    ∃ Y G b, m = predicate e Y G b ∧ Red X Y ∧ Red F G ∧ Red a b := by
  obtain ⟨_, _, rfl, j, k⟩ := Root.fromLam (A := base e) (b := applyTo (var 0) X F a) h
  cases (PredicateBinder.normal e).1.frozen j
  obtain ⟨_, _, l, t, q⟩ := Root.fromApp k
  obtain ⟨_, _, rfl, x, f⟩ := ContextForce.rigid l
  rcases q with rfl | ⟨_, _, eq, _⟩
  · exact ⟨_, _, _, rfl, x, f, t⟩
  cases eq

theorem matchDomain (h : R P [base e] (applyTo (var 0) X (lam A b) a) T) :
    ∃ Y, Red A Y ∧ R P [base e] a Y := by
  obtain ⟨D, _, k, t, _⟩ := Pair.appInv h
  obtain ⟨_, _, j, f, l⟩ := Pair.appInv k
  obtain ⟨_, _, q, _, u⟩ := Pair.appInv j
  have w : Red (base e) _ := Pair.varInv q .zero
  cases (PredicateBinder.normal e).1.frozen w
  rw [inst, NormalTelescope.arrSub] at u
  obtain ⟨_, _, m, d, y⟩ := u.pi_inv
  cases m
  obtain ⟨_, _, v, _, _⟩ := Repair.generation f
  have c := (Conv.red v).trans (Conv.red d).symm
  have g := (piParts (X := X) (Y := sort e) c).1
  have p := (y.sub (single (lam A b))).trans l
  rw [← inst, inst_ren_succ] at p
  obtain ⟨_, _, r, s, _⟩ := p.pi_inv
  cases r
  obtain ⟨_, ax, dx⟩ := (g.trans (Conv.red s)).join
  exact ⟨_, ax, .reduce rfl t dx⟩

theorem restore (h : Recover P [] (predicate e X (lam A b) a)) :
    ∃ Y D c u, Red X Y ∧ Red A D ∧ Red b c ∧ Red a u ∧
      ∃ T, R P [base e] (applyTo (var 0) Y (lam D c) u) T := by
  obtain ⟨_, k, _, v⟩ := h
  obtain ⟨_, _, _, rfl, j, l, t⟩ := stays k
  obtain ⟨_, _, rfl, x, f⟩ := Root.fromLam l
  obtain ⟨_, _, _, w, _⟩ := Repair.generation v
  exact ⟨_, _, _, _, j, x, f, t, _, w⟩

end FrontierResearch.PredicateHead
