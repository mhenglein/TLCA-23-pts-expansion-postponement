import EdgeExact

namespace FrontierResearch.IdentityEdge
open Tm Regular Root Spines Alternating Pivotal
open FirstGap (Upper Lower)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M : Pool S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {X Y A B T U f d k i m : Tm S} {xs : List (Tm S)}

/-- A type can keep getting R sorts without those sorts being unique. -/
def GoodType (P : Spec S) (Γ : List (Tm S)) (T : Tm S) :=
  ∀ ⦃Δ ρ⦄, Future P Γ Δ ρ → LambdaInput.Cofinal P Δ (T.ren ρ)

theorem moveType (x : GoodType P Γ T) (w : Future P Γ Δ ρ) :
    GoodType P Δ (T.ren ρ) := by
  intro Ξ τ z
  rw [ren_ren]
  exact x ⟨z.valid, fun h => by simpa only [ren_ren] using z.ordinary (w.ordinary h),
    fun h => by simpa only [ren_ren] using z.only (w.only h)⟩

theorem arrow (r : Rules P e) (v : Valid P .only Γ) (a : D P Γ A (sort s)) :
    D P Γ (pi A (sort e)) (sort e) :=
  .prod a (.wk (Subject.sound (v.sorts r.ax)) a) (r.rule _)

theorem arrowHandles (r : Rules P e) (g : LambdaInput.Cofinal P Γ T) :
    Handles P Γ (pi T (sort e)) (sort e) := by
  intro X path
  obtain ⟨_, _, rfl, h, z⟩ := path.pi_inv
  cases z.fromSort
  obtain ⟨_, _, p, d⟩ := g h
  exact ⟨_, _, .pi p .refl, .refl, .prod d (.wk ((valid d).sorts r.ax) d) (r.rule _)⟩

theorem arrowUpper (r : Rules P e) (v : Valid P .only Γ) (a : D P Γ A (sort s))
    (x : GoodType P Γ A) : Upper P Γ (pi A (sort e)) (sort e) := by
  refine ⟨arrow r v a, ⟨_, Subject.sound (v.sorts r.ax)⟩, ?_⟩
  intro Δ ρ w
  exact atSort (arrowHandles r (x w))

theorem weaken (v : Valid P .only Γ) (h : R P Γ X (sort s)) :
    Future P Γ (X :: Γ) Nat.succ :=
  ⟨v.extend h, fun d => .wk d (Subject.sound h), fun d => .wk d h⟩

theorem convertLow (a : Lower P Γ m A) (x : D P Γ X (sort s)) (c : Conv A X) :
    Lower P Γ m X := by
  have d := openLow P a
  exact close P ⟨.conv rfl d.1 x c, ⟨_, x⟩, d.2.2.change c⟩

/-- A test of the body against all lower inputs also handles any
    reduction under the binder, by using a fresh variable as input. -/
theorem bindHandles {b : Tm S} (r : Rules P e) (v : Valid P .only Γ)
    (a : D P Γ A (sort s)) (g : LambdaInput.Cofinal P Γ A)
    (z : ∀ ⦃Δ ρ m⦄, Future P Γ Δ ρ → Lower P Δ m (A.ren ρ) →
      Handles P Δ ((b.ren (under ρ)).inst m) (sort e)) :
    Handles P Γ (lam A b) (pi A (sort e)) := by
  intro V step
  obtain ⟨_, _, rfl, d, j⟩ := fromLam step
  obtain ⟨X, p, y, x⟩ := g d
  have w := weaken v x
  have l := varLower (.start x) (Subject.sound (.wk x x))
  have f : Handles P (X :: Γ) b (sort e) := by
    have h : Lower P (X :: Γ) (var 0) (A.ren Nat.succ) :=
      convertLow l (w.ordinary a) (.symm (.red ((d.trans y).ren _)))
    intro Y u
    exact z w h (by rw [ContextStep.cancel]; exact u)
  obtain ⟨_, _, t, u, k⟩ := f j
  cases u.fromSort
  exact ⟨_, _, .lam y t, .pi (d.trans y) .refl,
    .abs k (.prod x (.wk (v.sorts r.ax) x) (r.rule _))⟩

theorem combine {Ξ : List (Tm S)} {τ : Nat → Nat}
    (w : Future P Γ Δ ρ) (z : Future P Δ Ξ τ) : Future P Γ Ξ (fun i => τ (ρ i)) :=
  ⟨z.valid, fun h => by simpa only [ren_ren] using z.ordinary (w.ordinary h),
    fun h => by simpa only [ren_ren] using z.only (w.only h)⟩

theorem bindUpper {b : Tm S} (r : Rules P e) (a : D P Γ A (sort s))
    (y : D P (A :: Γ) b (sort e)) (g : GoodType P Γ A)
    (z : ∀ ⦃Δ ρ m⦄, Future P Γ Δ ρ → Lower P Δ m (A.ren ρ) →
      Handles P Δ ((b.ren (under ρ)).inst m) (sort e)) :
    Upper P Γ (lam A b) (pi A (sort e)) := by
  have x : D P Γ (pi A (sort e)) (sort e) := .prod a ((valid y).sorts r.ax) (r.rule _)
  refine ⟨.abs y x, ⟨_, x⟩, ?_⟩
  intro Δ ρ w xs U path
  change Spine P _ Δ (pi (A.ren ρ) (sort e)) xs U at path
  change Handles P Δ (feed (lam (A.ren ρ) (b.ren (under ρ))) xs) U
  cases path with
  | nil c =>
    intro Z d
    refine changeH (bindHandles r w.valid (w.ordinary a) (g w) ?_) c d
    intro Ξ τ m h l
    rw [ren_ren] at l
    rw [ren_ren]
    have eq : (fun i => under τ (under ρ i)) = under (fun i => τ (ρ i)) := by funext i; cases i <;> rfl
    rw [eq]
    intro V p
    exact z (combine w h) l p
  | @cons _ m X Y _ rest _ c _ _ use afterList =>
    obtain ⟨j, q⟩ := Uniqueness.piParts c
    have t : Conv (sort e) (Y.inst m) := convSub q (Tm.single m)
    have l := convertLow use (w.ordinary a) j.symm
    intro V p
    exact expandH (atSort (z w l) (afterList.change t))
      (feedRed (Red.beta (A := A.ren ρ)) rest) p

end FrontierResearch.IdentityEdge
