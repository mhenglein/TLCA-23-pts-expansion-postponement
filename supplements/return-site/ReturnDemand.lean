import ReturnPack

namespace FrontierResearch.ReturnSite
open Tm Regular
open ContextStep (sh underOne)
open HeadCall (CanType Recover)
open NormalTelescope (Rules)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q s : S}
  {A B T U V L a b c m n z : Tm S}

open NormalTelescope (wrap dummy dummySort)

/-- The lambda in the argument requires an R-sorted assignment
    for the value of the new variable, even after further reductions. -/
def demand (e : S) (L : Tm S) :=
  store e (dummy e (sh L)) (wrap e (var 0))

theorem demandSort (r : Rules P e) (l : R P Γ L (sort e)) :
    R P (L :: Γ) (demand e L) (sort e) := by
  have p := dummySort r (Has.wk l l)
  have t := ((valid l).extend l).sorts r.ax
  exact storeSort r (.abs (.wk (.start l) t) p) p

theorem demandLoss (r : Rules P e) (x : R P Γ z U)
    (no : ∀ ⦃v T s⦄, Red z v → R P Γ v T → R P Γ T (sort s) → False) :
    ¬ Recover P Γ ((demand e L).inst z) := by
  apply storeLoss (valid x)
  intro h
  change Recover P Γ (wrap e z) at h
  obtain ⟨_, _, _, a, b, c⟩ := ContextForce.sortedBody r.ax h
  exact no a b c

/-- If the wrapper is retained, an R assignment would sort
    a reduct of U. If it is contracted, recovery of b[z] follows. -/
theorem wrapperLoss (u : ¬ Recover P Γ U) (n : ¬ Recover P Γ (b.inst z)) :
    ¬ Recover P Γ (app (lam U b) z) := by
  rintro ⟨_, d, _, k⟩
  obtain ⟨_, _, t, s, j⟩ := Root.fromApp d
  obtain ⟨_, _, rfl, h, l⟩ := Root.fromLam t
  rcases j with rfl | ⟨_, _, eq, w⟩
  · obtain ⟨_, _, f, _, _⟩ := Pair.appInv k
    obtain ⟨_, _, _, _, y⟩ := Repair.generation f
    obtain ⟨_, q⟩ := domain y
    exact u ⟨_, h, _, q⟩
  · cases eq
    exact n ⟨_, ((Root.arg b s).trans (l.sub _)).trans w, _, k⟩

/-- For the same ordinary map, the expanded side can reduce
    inside the outer lambda. This removes the bad annotation U
    without specializing the body at z. -/
theorem split (r : Rules P e) (l : R P Γ L (sort e)) (d : Red L U)
    (x : R P Γ z U) (u : ¬ Recover P Γ U)
    (no : ∀ ⦃v T s⦄, Red z v → R P Γ v T → R P Γ T (sort s) → False) :
    ∃ K, D P Γ z L ∧ D P Γ K (pi L (sort e)) ∧
      (∃ J, Red (app (lam L (app (sh K) (var 0))) z) J ∧ R P Γ J (sort e)) ∧
      ¬ Recover P Γ (app K z) := by
  let b := demand e L
  have y : R P (L :: Γ) b (sort e) := demandSort r l
  have h := Subject.sound l
  have v := Subject.reduction h d
  have t := transport (Subject.sound y) (VisibleArgument.lowerMap h d)
  rw [sub_id] at t
  have p := Has.prod l (((valid l).extend l).sorts r.ax) (r.rule _)
  have q := Has.prod v (((valid v).extend v).sorts r.ax) (r.rule _)
  refine ⟨lam U b, .conv rfl (Subject.sound x) h (.symm (.red d)),
    .conv rfl (.abs t q) (Subject.sound p) (.symm (.red (.pi d .refl))),
    ⟨app (lam L b) z, .app (.lam .refl ?_) .refl,
      .app (B := sort e) (.reduce rfl (.abs y p) (.pi d .refl)) x⟩,
    wrapperLoss u (demandLoss r x no)⟩
  have a := Red.beta (A := sh U) (b := underOne b) (a := var 0)
  rwa [ContextStep.cancel] at a

end FrontierResearch.ReturnSite
