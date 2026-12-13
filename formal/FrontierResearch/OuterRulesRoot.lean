import FrontierResearch.OuterRulesProduct

namespace FrontierResearch.OneEntry.Outer
open Tm Regular ExtraArgument.Fixed Label Uniqueness
open Erasing (One)
open HeadCall (CanType Recover)

variable {Γ : List Term} {A B C W X Y M F G H L : Term}

abbrev E₀ : Term := sort (old e)
abbrev Q₀ : Term := sort (old q)

/-- Describe the possible answers using just the components. The second
    typing has to use the domain chosen by the first. -/
theorem components (d : D P Γ (pi F G) Q₀) :
    Recover P Γ (pi F G) ↔
      ∃ Z, Red F Z ∧ CanType P Γ Z ∧ Recover P (Z :: Γ) G := by
  constructor
  · rintro ⟨_,r,_,h⟩
    obtain ⟨_,_,rfl,l,k⟩ := r.pi_inv
    obtain ⟨_,f⟩ := domain h
    obtain ⟨_,g⟩ := codomain h
    exact ⟨_,l,⟨_,f⟩,_,k,_,g⟩
  · rintro ⟨Z,r,⟨_,f⟩,Y,t,_,g⟩
    have l := Red.pi r t
    cases view (Subject.reduction d l) with
    | prod u v w c =>
      cases sortEq c
      cases w with
      | keep h =>
        obtain ⟨rfl,rfl⟩ := inputs h
        exact ⟨_,l,_,.prod (atE u f) (atE v g) (Rule.keep gate.other)⟩

/-- If the domain can already be typed, no change to it is necessary. -/
theorem body (d : D P Γ (pi F G) Q₀) (x : CanType P Γ F) :
    Recover P Γ (pi F G) ↔ Recover P (F :: Γ) G := by
  rw [components d]
  constructor
  · rintro ⟨_,l,_,_,r,_,w⟩
    obtain ⟨_,h⟩ := x
    obtain ⟨_,t⟩ := domain d
    obtain ⟨_,y⟩ := ProductHead.someSort h t
    exact ⟨_,r,_,restore y l w⟩
  · exact fun g => ⟨_,.refl,x,g⟩

theorem rightBody (h : R P Γ (pi F G) Q₀) (r : One G Y) :
    Recover P Γ (pi F Y) ↔ Recover P (F :: Γ) Y := by
  obtain ⟨_,x⟩ := domain h
  exact body (Subject.reduction (Subject.sound h) (.pi .refl r.red)) ⟨_,x⟩

theorem rightDomain (h : R P Γ (pi F G) Q₀) (r : One F X) :
    Recover P Γ (pi X G) ↔ ∃ Z, Red X Z ∧ CanType P Γ Z ∧ Recover P (Z :: Γ) G :=
  components (Subject.reduction (Subject.sound h) (.pi r.red .refl))

theorem matched (f : R P Γ (app (lam A M) X) E₀)
    (k : ∃ Y, Red X Y ∧ R P Γ Y A) : Recover P Γ (M.inst X) := by
  obtain ⟨_,l,y⟩ := k
  obtain ⟨_,_,a,_,_⟩ := Pair.appInv f
  obtain ⟨_,_,_,v,_⟩ := Repair.generation a
  exact ⟨_,Root.arg M l,_,instantiate v y⟩

theorem unused (f : R P Γ (app (lam A (M.ren Nat.succ)) X) E₀) :
    CanType P Γ ((M.ren Nat.succ).inst X) := by
  obtain ⟨_,_,a,_,_⟩ := Pair.appInv f
  obtain ⟨_,_,_,v,_⟩ := Repair.generation a
  have h := Thin.drop (valid f) v (Red.refl (t := M.ren Nat.succ))
  rw [Thin.lower] at h
  rw [inst_ren_succ]
  exact ⟨_,h⟩

/-- A non-product left side can only contract at the root.
    The other reduction is strictly under a product. -/
theorem expose (f : R P Γ B E₀) (g : R P Γ C Q₀) (l : One B W) (r : One C W) :
    R P Γ B Q₀ ∨
    ∃ A M X, B = app (lam A M) X ∧ W = M.inst X ∧
      (Later Γ B (old q) ↔ Recover P Γ W) := by
  obtain ⟨_,_,rfl⟩ := product g
  cases l with
  | beta => exact .inr ⟨_,_,_,rfl,rfl,root g r⟩
  | cod i => exact .inl (upgrade g ((Conv.red (Red.pi .refl i.red)).trans (.symm (.red r.red))) f)
  | dom i => exact .inl (upgrade g ((Conv.red (Red.pi i.red .refl)).trans (.symm (.red r.red))) f)
  | _ => cases r

private theorem introduced (f : R P Γ (app (lam A M) X) E₀) (g : R P Γ C Q₀)
    (r : One C (M.inst X)) (no : ¬ Recover P Γ (M.inst X)) :
    ∃ F G, M = pi F G := by
  obtain ⟨_,_,rfl⟩ := product g
  obtain ⟨_,_,t,_,_⟩ := r.red.pi_inv
  cases M with
  | pi => exact ⟨_,_,rfl⟩
  | var i =>
    cases i with
    | zero =>
      obtain ⟨_,_,_,y,_⟩ := Pair.appInv f
      exact (no ⟨_,.refl,_,y⟩).elim
    | succ => cases t
  | _ => cases t

/-- All actual witnesses to the negative conclusion must have an
    unmatched, used argument and a literal product in the function body. -/
theorem failure (f : R P Γ B E₀) (g : R P Γ C Q₀) (l : One B W) (r : One C W)
    (no : ¬ Later Γ B (old q)) :
    ∃ A F G X L, B = app (lam A (pi F G)) X ∧ W = (pi F G).inst X ∧
      R P Γ X L ∧ Red A L ∧ R P (A :: Γ) (pi F G) E₀ ∧
      (¬ ∃ Y, Red X Y ∧ R P Γ Y A) ∧ (¬ ∃ Z : Term, pi F G = Z.ren Nat.succ) ∧
      ¬ Recover P Γ W := by
  rcases expose f g l r with h | ⟨A,M,X,rfl,rfl,t⟩
  · exact (no ⟨_,.refl,h⟩).elim
  have bad := fun k => no (t.mpr k)
  obtain ⟨F,G,rfl⟩ := introduced f g r bad
  obtain ⟨_,_,fn,x,w⟩ := Pair.appInv f
  obtain ⟨_,_,j,m,_⟩ := Repair.generation fn
  obtain ⟨_,_,k,d,y⟩ := j.pi_inv
  cases k
  have m' : R P (A :: Γ) (pi F G) E₀ := by
    cases view (Subject.sound m) with
    | prod _ _ _ eq =>
      obtain ⟨_,j₁,j₂⟩ := eq.join
      rw [j₁.fromSort] at j₂
      have a := j₂.sub (single X)
      have o := (Conv.red a).symm.trans (.red ((y.sub (single X)).trans w))
      cases sortEq o
      exact .reduce rfl m j₂
  refine ⟨_,_,_,_,_,rfl,rfl,x,d,m',fun k => bad (matched f k),?_,bad⟩
  rintro ⟨Z,z⟩
  rw [z] at f bad
  exact bad ⟨_,.refl,unused f⟩

end FrontierResearch.OneEntry.Outer
