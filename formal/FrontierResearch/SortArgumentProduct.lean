import FrontierResearch.SortArgument

namespace FrontierResearch.SortArgument
open Tm Regular ContextStep TwinStream
open HeadCall (CanType Recover)
open PairWitness (box hide)
open Universal (Ω Code)
universe u v
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {W X Y A B D V Z b a T : Tm S} {e p : S}

/-- Standardization exposes some product. Its first component
    reduces to e, but it need not be e as written. -/
theorem firstProduct (only : ∀ {s}, P.ax e s → s = e)
    (d : CanType P (W :: Γ) (call e)) :
    ∃ A B, Head W (pi A B) ∧ Red A (sort e) := by
  obtain ⟨_,f⟩ := expose only d
  obtain ⟨A,B,h⟩ := HeadFrame.readyOf (WeakHead.standard f)
  obtain ⟨_,_,eq,k,_⟩ := (h.factor f).pi_inv
  cases eq
  exact ⟨_,_,h,k⟩

/-- Every assignment lies below the specialized head codomain. -/
theorem principal (h : Head W (pi A B)) (d : R P (W :: Γ) (call e) T) :
    Red (sh (B.inst (sort e))) T := by
  obtain ⟨_,_,f,_,t⟩ := Pair.appInv d
  obtain ⟨_,_,eq,_,m⟩ := ((h.ren Nat.succ).factor (Pair.varInv f .zero)).pi_inv
  cases eq
  unfold sh
  rw [ren_inst]
  exact (m.sub (single (sort e))).trans t

theorem readResult (r : ContextInput.Rules P e) (w : R P Γ W (sort e))
    (h : Head W (pi A B)) (t : CanType P (W :: Γ) (five e)) :
    Recover P Γ (B.inst (sort e)) := by
  obtain ⟨_,_,_,p,z,y⟩ := ContextForce.sortedBody (m := call e) r.ax ⟨_,.refl,t⟩
  obtain ⟨_,rfl,l⟩ := ContextForce.spine p
  cases l.fromSort
  exact ContextForce.drop (valid w) ⟨_,principal h z,_,y⟩

theorem extract (r : ContextInput.Rules P e) (w : R P Γ W (sort e))
    (h : Head W (box e D)) (t : CanType P (W :: Γ) (five e)) :
    Recover P Γ D := by
  have v := readResult r w h t
  unfold PairWitness.up at v
  rwa [inst_ren_succ] at v

section
open Erasing (Term)
variable {Δ : List Term} {U L M N : Term}

/-- No R sorting of the reached product is needed. The original
    sorting of U and ordinary subject reduction give the D sorting. -/
theorem sortResult (w : R Ω Δ U Erasing.e) (h : Red U (pi L M))
    (l : Red L Erasing.e) (p : Red (M.inst Erasing.e) N)
    (z : CanType Ω Δ N) : R Ω Δ N Erasing.e := by
  cases Uniqueness.view (Subject.reduction (Subject.sound w) h) with
  | prod x y r c =>
    cases Uniqueness.sortEq c
    cases (DisjointProduct.ruleFresh r).mpr rfl
    have s := (valid (Subject.sound w)).sorts ContextForce.rules.ax
    have d := Subject.reduction (instantiate y (.conv rfl s x (.symm (.red l)))) p
    obtain ⟨_,v⟩ := z
    obtain ⟨_,k⟩ := ProductHead.someSort v d
    cases (DisjointProduct.same (SortPaths.joint (Subject.sound k) d (.red .refl))).mpr rfl
    exact k

/-- The first exposed product may depend on its argument.
    The test then concerns its specialized codomain only. -/
theorem dependent (w : R Ω Δ U Erasing.e) (h : Head U (pi L M))
    (l : Red L Erasing.e) :
    CanType Ω (U :: Δ) (five none) ↔ Recover Ω Δ (M.inst Erasing.e) := by
  refine ⟨readResult ContextForce.rules w h,?_⟩
  rintro ⟨N,p,z⟩
  have v := sortResult w h.red l p z
  have y := applyAtSort ContextForce.rules w (h.red.trans (.pi l .refl))
  have s := (valid y).sorts ContextForce.rules.ax
  exact ⟨_,.abs (.wk (.reduce rfl y (p.ren Nat.succ)) s)
    (.prod s (.wk (.wk v w) s) (ContextForce.rules.rule _))⟩
end

/-- For an arbitrary reduction to a possibly dependent product,
    any R-typable product below W suffices. -/
theorem positive {Γ : List Erasing.Term} {W X Y : Erasing.Term}
    (w : R Ω Γ W Erasing.e) (d : CanType Ω (W :: Γ) (call none))
    (k : Red W (pi X Y)) (v : CanType Ω Γ (pi X Y)) :
    CanType Ω (W :: Γ) (five none) := by
  obtain ⟨_,g⟩ := v
  obtain ⟨_,f⟩ := expose (by rintro (_|_) a; rfl; cases a) d
  exact fromProduct ContextForce.rules (fun j => (DisjointProduct.ruleFresh j).mpr rfl)
    w f k (DisjointProduct.upgrade w g k)

theorem pointwise {Γ : List Erasing.Term} {W D : Erasing.Term}
    (w : R Ω Γ W Erasing.e) (h : Head W (box none D)) :
    CanType Ω (W :: Γ) (five none) ↔ Recover Ω Γ D := by
  have v := dependent w h .refl
  unfold PairWitness.up at v
  rwa [inst_ren_succ] at v

theorem productCriterion {Γ : List Erasing.Term} {W D : Erasing.Term}
    (w : R Ω Γ W Erasing.e) (h : Head W (box none D)) :
    CanType Ω (W :: Γ) (five none) ↔
      ∃ A B, Red W (pi A B) ∧ CanType Ω Γ (pi A B) := by
  constructor
  · intro x
    obtain ⟨N,l,z⟩ := (pointwise w h).mp x
    have m : Red ((PairWitness.up D).inst Erasing.e) N := by
      unfold PairWitness.up
      rwa [inst_ren_succ]
    have v := sortResult w h.red .refl m z
    have s := (valid w).sorts ContextForce.rules.ax
    exact ⟨_,_,h.red.trans (PairWitness.boxRed none l),_,.prod s (.wk v s)
      (ContextForce.rules.rule _)⟩
  · rintro ⟨_,_,k,v⟩
    exact positive w ⟨_,applyAtSort ContextForce.rules w h.red⟩ k v

end FrontierResearch.SortArgument
