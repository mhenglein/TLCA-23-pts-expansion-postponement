import FrontierResearch.MarkedStop

namespace FrontierResearch.MarkedStop
open Tm Regular ContextStep
open Erasing (One)
universe u
variable {S : Type u} {a b m n A B X Y Z T U V : Tm S}
  {σ : Nat → Tm S} {τ : Tm S → Nat → Tm S} {ρ κ : Nat → Nat} {i : Nat}
open HeadCall (CanType)
variable {P : Spec S} {Γ : List (Tm S)} {q : S}

private theorem liftEq {A : Tm S} (v : Valid P .only Γ)
    (e : ∀ j, CanType P Γ (σ j) → ρ j = κ j) :
    ∀ j, CanType P (A :: Γ) (lift σ j) → under ρ j = under κ j := by
  rintro (_|j) ⟨_,y⟩
  · rfl
  have d := Thin.drop v (m := σ j) y .refl
  change R P Γ ((sh (σ j)).ren Nat.pred) _ at d
  rw [sh, Thin.lower] at d
  exact congrArg Nat.succ (e j ⟨_,d⟩)

/-- Any position on which two renamings disagree must have an
    untypable image. Therefore a well typed instance cannot use it. -/
private theorem absent (r : R P Γ (Z.sub σ) T)
    (e : ∀ j, CanType P Γ (σ j) → ρ j = κ j) : Z.ren ρ = Z.ren κ := by
  induction Z generalizing Γ σ T ρ κ with
  | var j => exact congrArg var (e j ⟨_,r⟩)
  | sort => rfl
  | app _ _ l k =>
    obtain ⟨_,_,g,a,_⟩ := Pair.appInv r
    rw [ren,ren,l g e,k a e]
  | lam A b l k =>
    obtain ⟨_,_,_,y,p⟩ := Repair.generation r
    obtain ⟨_,x⟩ := domain p
    rw [ren,ren,l x e,k y (liftEq (valid x) e)]
  | pi A b l k =>
    obtain ⟨_,x⟩ := domain r
    obtain ⟨_,y⟩ := codomain r
    rw [ren,ren,l x e,k y (liftEq (valid x) e)]

theorem read (h : Red Z (mark i)) (d : R P Γ (Z.inst a) T) :
    CanType P Γ a := by
  apply Classical.byContradiction
  intro n
  have q : Z.ren id = Z.ren (fun j => if j = 0 then 1 else j) := by
    apply absent (σ := single a) d
    rintro (_|j) c
    · exact (n c).elim
    · rfl
  have p := Thin.through h q
  cases (Tm.app.inj p).2

private theorem inOne {Δ : List (Tm Unit)} {b : Tm Unit}
    {s : Unit} (d : D Delay.P Δ (app (var i) b) (sort s))
    (v : Valid Delay.P .only Δ) (h : CanType Delay.P Δ b) :
    R Delay.P Δ (app (var i) b) (sort s) := by
  cases Uniqueness.view d with
  | app x y c =>
    obtain ⟨_,r,g⟩ := BareResult.Bare.var.infer v x
    obtain ⟨_,_,rfl,l,t⟩ := r.pi_inv
    obtain ⟨_,a⟩ := h
    obtain ⟨_,p,q⟩ := ((Conv.red l).symm.trans
      (Uniqueness.unique Reflection.oneSort.1 y (Subject.sound a))).join
    obtain ⟨_,z,j⟩ := ((Conv.red (t.sub (single b))).symm.trans c).join
    cases j.fromSort
    exact .reduce rfl (.app (.reduce rfl g (.pi p .refl)) (.reduce rfl a q)) z

/-- Recover the exact sort, using the occurrence in the old product
    premise. The current ordinary argument need not have an R sorting. -/
theorem restore (c : Uniqueness.Reforms P) (h : Red Z (mark i))
    (d : R P Γ (Z.inst a) (sort q)) : R P Γ (app (var i) a) (sort q) := by
  have w : D P Γ (app (var i) a) (sort q) :=
    Subject.reduction (Subject.sound d) (h.sub (single a))
  obtain ⟨_,t⟩ := read h d
  have r := Collapse.typing t
  have g := inOne (Collapse.typing w) (valid r) ⟨_,r⟩
  obtain ⟨_,f,x,_⟩ := Reflection.reflection c w g
  obtain ⟨_,l,j⟩ := x.join
  cases j.fromSort
  exact .reduce rfl f l

/-- It suffices that the variable is present. No particular shape
    of the surrounding application is needed. -/
theorem readOccurrence (d : R P Γ (Z.inst a) T)
    (h : Z.ren id ≠ Z.ren (fun j => if j = 0 then 1 else j)) : CanType P Γ a := by
  apply Classical.byContradiction
  intro n
  apply h
  apply absent (σ := single a) d
  rintro (_|j) c
  · exact (n c).elim
  · rfl

end FrontierResearch.MarkedStop
