import FrontierResearch.ExtraArgument.Stream
import FrontierResearch.Pair

/-!
Each open stage has type ★ → ★ in R. This is proved from the parts
of its application spine, without assuming subject reduction in R.
-/
namespace FrontierResearch.ExtraArgument
open Tm Regular Uniqueness
open Loop (Term s pow U step plus)
open DemandTest (C)
open Delay (P)
variable {Γ : List Term} {A b y f a T : Term}

private def Assigned (Γ : List Term) (m : Term) := ∃ V, R P Γ m V

private theorem pieces (d : Assigned Γ (app f a)) : Assigned Γ f ∧ Assigned Γ a := by
  obtain ⟨_, h⟩ := d
  obtain ⟨_, _, g, k, _⟩ := Pair.appInv h
  exact ⟨⟨_, g⟩, ⟨_, k⟩⟩

private theorem pre (d : Assigned Γ (lam A b)) (u : R P (A :: Γ) y (shift1 A)) :
    Assigned Γ (lam A (app (shift1 (lam A b)) y)) := by
  obtain ⟨_, t⟩ := d
  obtain ⟨_, _, _, k, z⟩ := Repair.generation t
  obtain ⟨_, v⟩ := domain z
  obtain ⟨_, w⟩ := codomain z
  exact ⟨_, .abs (s := ()) (Has.app (.wk (.abs k z) v) u)
    (.prod v (instantiate (Regular.below w v) u) trivial)⟩

private theorem one : Functional P :=
  ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

private theorem combine (d : D P Γ (app f a) T) (g : Assigned Γ f) (k : Assigned Γ a) :
    Assigned Γ (app f a) := by
  obtain ⟨_, h⟩ := g
  obtain ⟨_, z⟩ := k
  cases view d with
  | app u v _ =>
    obtain ⟨_, b, c⟩ := (unique one (Subject.sound h) u).join
    obtain ⟨_, _, rfl, l, _⟩ := c.pi_inv
    obtain ⟨_, e, r⟩ := ((unique one (Subject.sound z) v).trans (.red l)).join
    exact ⟨_, .app (.reduce rfl h (b.trans (.pi r .refl))) (.reduce rfl z e)⟩

private theorem plusArg :
    R P [pow U, op] (plus (var 0)) (shift1 (pow U)) := by
  have d : R P [op] (pow U) s := Certify.sound (k := 25) (valid openSeed) rfl
  exact Certify.sound (k := 25) (valid (Has.start d)) rfl

private theorem shiftArg :
    R P [U, op] (Loop.shift (var 0)) (shift1 U) := by
  have d : R P [op] U s := Certify.sound (k := 25) (valid openSeed) rfl
  exact Certify.sound (k := 25) (valid (Has.start d)) rfl

private theorem parts (i : Nat) :
    Assigned [op] (C i) ∧ Assigned [op] (H (var 0) i) := by
  induction i with
  | zero =>
    have h : Assigned [op] (stream (var 0) 0) := ⟨_, openSeed⟩
    exact ⟨(pieces (pieces (pieces h).1).1).1, (pieces (pieces h).1).2⟩
  | succ i ih =>
    cases i <;> exact ⟨pre ih.1 plusArg, pre ih.2 shiftArg⟩

private theorem ordinary (i : Nat) : D P [op] (stream (var 0) i) family := by
  induction i with
  | zero => exact Subject.sound openSeed
  | succ i ih =>
    have h := Subject.reduction ih (unfoldStream (var 0) i).red
    cases view h with
    | app g k _ =>
      cases view g with
      | varAt l c =>
        cases l
        have z : R P [op] family s := Certify.sound (k := 12) (valid openSeed) rfl
        exact .conv rfl k (Subject.sound z) (piParts c).1.symm

theorem openStage (i : Nat) : R P [op] (stream (var 0) i) family := by
  have h : Assigned [op] (stream (var 0) 0) := ⟨_, openSeed⟩
  have z : Assigned [op] predTy := (pieces (pieces (pieces h).1).1).2
  have d := ordinary i
  have g : Assigned [op] (stream (var 0) i) := by
    refine combine d ?_ (parts (i+1)).1
    cases view d with
    | app v _ _ =>
      refine combine v ?_ (parts i).2
      cases view v with
      | app w _ _ => exact combine w (parts i).1 z
  obtain ⟨_, v⟩ := g
  obtain ⟨_, r, q⟩ := (unique one (Subject.sound v) d).join
  obtain ⟨_, _, rfl, l, b⟩ := q.pi_inv
  cases l.fromSort
  cases b.fromSort
  exact .reduce rfl v r

private theorem subStream (i : Nat) (σ : Nat → Term) :
    (stream (var 0) i).sub σ = stream (σ 0) i := by
  have left (n : Nat) : (C n).sub σ = C n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (step (C n)).sub σ = step (C n)
      simp only [step, sub, sub_ren_succ, ih]
      rfl
  have right (n : Nat) : (H (var 0) n).sub σ = H (σ 0) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [H, H]
      simp only [plus, sub, sub_ren_succ, ih]
      rfl
  unfold stream recur
  have more : (step (C i)).sub σ = step (C i) := left (i+1)
  simp only [sub, left, right, more]
  rfl

theorem specialized {F : Term} (d : R P Γ F op) (i : Nat) :
    R P Γ (stream F i) family := by
  have u : MapTo P .only [op] Γ (fun _ => F) := by
    refine ⟨valid d, ?_⟩
    intro j A h
    cases h with
    | zero => exact d
    | succ z => cases z
  have v := transport (openStage i) u
  rw [subStream] at v
  exact v

end FrontierResearch.ExtraArgument
