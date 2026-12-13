import FrontierResearch.CompatibleSubstitutions.NestedDescent

namespace FrontierResearch.CompatibleSubstitutions.Nested
open Tm Regular ContextStep ContextInput OneHead
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {a V T A B c : Tm S} {e : S}

def inner (e : S) : Tm S := eta e (var 0)
def target (e : S) : Tm S := tagged (var 0) (inner e)
def start (e : S) (T a : Tm S) :=
  app (app (var 0) (sh a)) (app (lam (sh (arrow e T)) (inner e)) (sh a))

theorem instanceEq (e : S) (a : Tm S) : (target e).inst (sh a) = tag e a := by
  change app (app ((sh (var 0)).inst (sh a)) (sh a)) (eta e (sh a)) = _
  rw [inst_ren_succ]
  simp only [tag, eta, sh, ren, ren_ren, under]

theorem create (r : Rules P e) (t : R P Γ T (sort e))
    (g : R P Γ a (arrow e V)) (p : Red T V) :
    Layer P e (H e T :: Γ) (sh (arrow e T)) (target e) (sh a) (start e T a) := by
  have w := formed r t
  let Z := sh (arrow e T)
  have z : R P (H e T :: Γ) Z (sort e) := .wk (arrowSort r t) w
  have k : R P (H e T :: Γ) (var 0) (checker e Z (sh Z)) := by
    have h := Has.start w
    simpa only [H, checker, Z, sh, ren, ren_ren, under] using h
  have b : R P (Z :: H e T :: Γ) (inner e) (sh Z) := by
    have f : R P (Z :: H e T :: Γ) (var 0) (sh Z) := .start z
    have j : R P (Z :: H e T :: Γ) (sh Z) (sort e) := .wk z z
    unfold Z at f j ⊢
    rw [shiftArrow, shiftArrow] at f j ⊢
    exact etaIntro r f j
  have q : R P (H e T :: Γ) (pi Z (sh Z)) (sort e) := .prod z (.wk z z) (r.rule _)
  have f := Has.abs b q
  obtain ⟨x,u⟩ := formations r z k f b
  have y := Has.wk g w
  have l : Red Z (sh (arrow e V)) := (Red.pi .refl (p.ren Nat.succ)).ren _
  obtain ⟨_, h⟩ := useBefore k f x y l
  refine ⟨formG r u ?_,h,⟨_,l,y⟩,?_,?_⟩
  · exact .app (B := sort e) (fresh z k) b
  · exact ContextForce.assignmentStep _ _ _ _
  · rw [instanceEq]
    intro loop
    obtain ⟨_, _, eq, _, l⟩ := ContextForce.rigid loop
    cases eq
    obtain ⟨_, _, eq, _, _⟩ := Root.fromLam l
    cases eq

/-- A tower keeps the truth value of the bottom obligation, including
    when no sorted answer is assumed. -/
inductive Stack (P : Spec S) (e : S) (Γ : List (Tm S)) (V : Tm S) :
    Nat → List (Tm S) → Tm S → Prop
  | base : Stack P e Γ V 0 Γ V
  | add {n : Nat} {Δ A B c T : _} :
      Stack P e Γ V n Δ (B.inst c) → Layer P e Δ A B c T →
      Stack P e Γ V (n+1) (H e (sh T) :: G e A B :: Δ) (tag e (call c))

theorem invariant {n : Nat} {Δ : List (Tm S)} {Y : Tm S}
    (r : Rules P e) (s : Stack P e Γ V n Δ Y) :
    Δ.length = Γ.length + 2*n ∧ (BelowArrow P Δ e Y ↔ BelowArrow P Γ e V) := by
  induction s with
  | base => exact ⟨by simp,Iff.rfl⟩
  | add _ d ih =>
    refine ⟨?_,(d.iff r).trans ih.2⟩
    simp only [List.length_cons]
    omega

theorem tower (r : Rules P e) (d : Layer P e Γ A B c T) (n : Nat) :
    ∃ Δ A' B' c' T', Stack P e Γ (B.inst c) n Δ (B'.inst c') ∧ Layer P e Δ A' B' c' T' := by
  induction n with
  | zero => exact ⟨_,_,_,_,_,.base,d⟩
  | succ n ih =>
    obtain ⟨Δ, X, Y, v, W, k, j⟩ := ih
    obtain ⟨_, p, y⟩ := j.arg
    have f := create r (Has.wk j.old j.decl) (callG j.decl y p) j.step.red
    refine ⟨_,_,_,_,_,?_,f⟩
    rw [instanceEq]
    exact .add k j

end FrontierResearch.CompatibleSubstitutions.Nested
