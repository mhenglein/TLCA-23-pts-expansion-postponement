import FrontierResearch.PairWitness.Failure
import FrontierResearch.PairWitness.Stream
import FrontierResearch.PairWitness.Descent

namespace FrontierResearch.PairWitness.Controls
open Tm Regular Stages
abbrev S := Larger Unit
abbrev Term := Tm S
def Q := extend Delay.P ()
def e : S := old ()
def q : S := last
def r : S := testSort
def E : Term := sort e
def A (X : Term) := app (lam E E) X
def b (X : Term) := pi (up X) (var 1)
def J (X : Term) := pi X E
def I (X : Term) := app (lam (A X) (b X)) E
def U (X : Term) := hide e (A X) (b X) E
def V (X : Term) := box e (I X)

theorem spec : Gate Q e q r := gate (P := Delay.P) trivial trivial
private theorem star : R Q [] E E := .ax spec.base

theorem body (X : Term) : (b X).inst E = J X := by
  change pi ((up X).inst E) E = _
  rw [inst_ren_succ]
  rfl

theorem both (X : Term) :
    WeakHead.Step (U X) (box e (J X)) ∧ Erasing.One (I X) (J X) := by
  rw [← body]
  exact ⟨root _ _ _ _, .beta⟩

/-- This is a strict join. After the mandatory root step of U, the
    codomain is already a product. In V it is still an application. -/
theorem strict (X : Term) : ¬ Red (U X) (V X) ∧ ¬ Red (V X) (U X) := by
  constructor
  · intro h
    have d := (TwinStream.Head.cons (both X).1 .nil).factor h
    obtain ⟨_, _, eq, _, m⟩ := d.pi_inv
    cases eq
    obtain ⟨_, _, bad, _⟩ := m.pi_inv
    cases bad
  · intro h
    obtain ⟨_, _, bad, _⟩ := h.pi_inv
    cases bad

private theorem assignedSort {Γ : List Term} {s : S} {T : Term} (h : R Q Γ (sort s) T) :
    ∃ t, T = sort t := by
  generalize eq : sort s = m at h
  induction h generalizing s with
  | ax => exact ⟨_, rfl⟩
  | @wk _ m _ _ _ _ _ i _ =>
    cases m with
    | sort =>
      obtain ⟨_, rfl⟩ := i rfl
      exact ⟨_, rfl⟩
    | _ => cases eq
  | reduce _ _ l i =>
    obtain ⟨_, rfl⟩ := i eq
    exact ⟨_, l.fromSort⟩
  | conv bad => cases bad
  | _ => cases eq

theorem mismatch (X : Term) :
    (∀ a, Red E a → ¬ R Q [] a (A X)) ∧ (¬ D Q [] (U X) (sort q)) ∧
    (∀ T, ¬ R Q [] (app E E) T) := by
  refine ⟨?_, fun d => notApp spec d, ?_⟩
  · intro a h k
    cases h.fromSort
    obtain ⟨_, bad⟩ := assignedSort k
    cases bad
  · intro T h
    obtain ⟨_, _, f, _⟩ := Pair.appInv h
    obtain ⟨_, bad⟩ := assignedSort f
    cases bad

theorem setup {X} (x : R Q [] X E) :
    R Q [] (V X) (sort q) ∧ R Q [] (U X) E ∧ R Q [] (J X) E ∧
    R Q [] (A X) E ∧ R Q [A X] (b X) E ∧ R Q [] (I X) E := by
  have a : R Q [] (A X) E :=
    .app (B := E) (.abs (.wk star star) (.prod star (.wk star star) spec.self)) x
  have l : Red (A X) E := .beta (b := E)
  have z : R Q [A X] (var 0) E := .reduce rfl (.start a) (l.ren Nat.succ)
  have k : R Q [A X] (b X) E := .prod (.wk x a) (.wk z (.wk x a)) spec.self
  have w := Has.prod a (.wk star a) spec.self
  have i : R Q [] (I X) E := .app (B := E) (.reduce rfl (.abs k w) (.pi l .refl)) star
  have m := Has.prod (.wk star a) (.wk k (.wk star a)) spec.self
  exact ⟨.prod star (.wk i star) spec.other,
    .app (B := E) (.reduce rfl (.abs m w) (.pi l .refl)) star,
    .prod x (.wk star x) spec.self, a, k, i⟩

/-- No normalization or finite upper bound on the stage. -/
theorem passing (i : Nat) :
    let X := stage e i
    let Γ := outer e r [] (V X)
    R Q Γ (W e r (V X)) E ∧ R Q Γ (up (U X)) E ∧
    R Q (pair e r [] (V X) (U X)) call (up (tag r)) ∧
    Answer Q Γ (W e r (V X)) (up (U X)) := by
  obtain ⟨v, u, j, _⟩ := setup (sorted spec i)
  refine ⟨declaration spec v, .wk u (forms spec v),
    input spec v u (join e _ (Erasing.One.beta (b := b _) (a := E)).red), ?_⟩
  apply (fork spec v u (Erasing.One.beta (b := b _) (a := E)).red).mpr
  rw [body]
  exact ⟨_, .refl, j⟩

theorem noNormal {i : Nat} {T : Term} (h : Red (J (stage e i)) T) :
    ∃ Y, Red T Y ∧ Y ≠ T := by
  obtain ⟨_, _, rfl, l, _⟩ := h.pi_inv
  obtain ⟨_, d, m⟩ := grows l
  exact ⟨_, .pi d .refl, fun eq => Nat.ne_of_lt m (congrArg TwinStream.depth (Tm.pi.inj eq).1.symm)⟩

open ContextInput ContextStep

/-- The more restrictive failure shape, including the repeated argument
    and the rigid head. The inner contractum has no normal form. -/
theorem repeated (i : Nat) :
    let X := stage e i
    let Γ := [checker e (A X) E]
    let L := up (A X)
    let m := underOne (b X)
    let t := tagged (var 0) m
    let V' := box e (beforeCall L m E)
    let U' := hide e L t E
    R Q Γ V' (sort q) ∧ R Q Γ U' E ∧ R Q Γ (afterCall m E) E ∧
    (∀ x, Red E x → ¬ R Q Γ x L) ∧ ¬ Red U' V' ∧ ¬ Red V' U' ∧
    (∀ Y, Red (afterCall m E) Y → ∃ Z, Red Y Z ∧ Z ≠ Y) ∧
    Answer Q (outer e r Γ V') (W e r V') (up U') := by
  let X := stage e i
  let Γ := [checker e (A X) E]
  let L := up (A X)
  let m := underOne (b X)
  let t := tagged (var 0) m
  obtain ⟨_, _, j, a, z, f⟩ := setup (sorted spec i)
  have s := Has.wk star a
  have c := Has.prod a (.prod s (.wk s s) spec.self) spec.self
  have k : R Q Γ (var 0) (checker e L E) := .start c
  have w := Has.wk star c
  have l : Red L E := (show Red (A X) E from .beta (b := E)).ren Nat.succ
  have h : R Q Γ (app (var 0) E) (pi E E) :=
    .app (B := pi E E) (.reduce rfl k (.pi l .refl)) w
  have p : R Q Γ (beforeCall L m E) E := .app (B := E) h (.wk f c)
  have v := Has.prod w (.wk p w) spec.other
  have y := Has.wk a c
  have o : R Q (L :: Γ) t E := .app (B := E) (fresh y k) (Regular.below z c)
  have g := Has.wk w y
  have b' := Has.abs (.prod g (.wk o g) spec.self) (.prod y g spec.self)
  have u : R Q Γ (hide e L t E) E := .app (B := E) (.reduce rfl b' (.pi l .refl)) w
  have eq : m.inst E = up (J X) := by
    change (underOne (b X)).inst (up E) = _
    rw [← ren_inst, body]
  have result : R Q Γ (afterCall m E) E := by
    unfold afterCall
    rw [eq]
    exact .app (B := E) h (.wk j c)
  refine ⟨v, u, result, ?_, ?_, ?_, ?_, ?_⟩
  · intro x d k'
    cases d.fromSort
    obtain ⟨_, bad⟩ := assignedSort k'
    cases bad
  · intro d
    have b₁ := (TwinStream.Head.cons (root e L t E) .nil).factor d
    obtain ⟨_, _, eq₁, _, q₁⟩ := b₁.pi_inv
    cases eq₁
    change Red (up (afterCall m E)) (up (beforeCall L m E)) at q₁
    have a₁ := q₁.ren Nat.pred
    unfold up at a₁
    rw [Thin.lower, Thin.lower, afterCall, eq] at a₁
    obtain ⟨_, _, h₁, _, r₁⟩ := ContextForce.rigid a₁
    cases h₁
    obtain ⟨_, _, bad, _⟩ := r₁.pi_inv
    cases bad
  · intro d
    obtain ⟨_, _, bad, _⟩ := d.pi_inv
    cases bad
  · intro Y d
    obtain ⟨_, _, rfl, _, r₁⟩ := ContextForce.rigid d
    rw [eq] at r₁
    have restore {M : Term} (p : Red (up (J X)) M) : (M.ren Nat.pred).ren Nat.succ = M := by
      rw [ren_ren]
      have g : (up (J X)).ren (Nat.succ ∘ Nat.pred) = (up (J X)).ren id := by
        simp only [up, ren_ren]
        rfl
      exact (Thin.through p g).trans (Spines.renId M)
    have a' := r₁.ren Nat.pred
    unfold up at a'
    rw [Thin.lower] at a'
    obtain ⟨_, d', ne⟩ := noNormal a'
    have g' := d'.ren Nat.succ
    rw [restore r₁] at g'
    refine ⟨_, .app .refl g', fun eq' => ne ?_⟩
    have c' := congrArg (fun m : Term => m.ren Nat.pred) (Tm.app.inj eq').2
    exact (Thin.lower _).symm.trans c'
  · have d : Erasing.One (beforeCall L m E) (t.inst E) := .arg .beta
    exact (fork spec v u d.red).mpr ⟨_, .refl, result⟩

end FrontierResearch.PairWitness.Controls
