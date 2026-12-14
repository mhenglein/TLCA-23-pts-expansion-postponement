import FrontierResearch.AppliedHoleTrace

namespace FrontierResearch.AppliedHole
open Tm Regular
open ContextStep (sh)
open Loop (Term s)
open Delay (P)
variable {Γ Z : List Term} {A B T U V W f g b c a d m t r p u v : Term} {σ : Nat → Term}
  {i j k l : Nat}

variable {o : Term}

theorem atResult (v : Ready Γ i o) (g : Conv (pi A B) (family i o))
    (d : D P Γ (pi A B) s) (b₀ : good Γ b) :
    Trace Γ i o (B.inst b) (app (var i) (app b o)) := by
  obtain ⟨a, y⟩ := Uniqueness.piParts g
  have u := initial (B := B) b₀ o
  have w := altered d b₀ (Subject.sound v.point) a
  rw [← fillInst] at u w
  have k := convSub y (single b)
  rw [← inst, ← inst, resultInst] at k
  exact .stop u w (fillMark y) k

theorem headNotProduct : SortWitness.NoPi (app (var i) b) := by
  intro A B r
  obtain ⟨_, _, p, _, t⟩ := Root.fromApp r
  cases BareResult.Bare.var.fixed p
  rcases t with u | ⟨_, _, u, _⟩ <;> cases u

theorem applyType (v : Ready Γ i o) (p : D P Γ (pi A B) s)
    (g : R P Γ f U) (y : R P Γ a V)
    (u : Trace Γ i o (pi A B) U) (t : Trace Γ i o A V) :
    ∃ W, Trace Γ i o (B.inst a) W ∧ R P Γ (app f a) W := by
  generalize eq : pi A B = m at u
  cases u with
  | same =>
    cases eq
    exact ⟨_, .same, NormalTelescope.applyConv g y t.conv.symm⟩
  | cod d z =>
    cases eq
    have j := Has.conv rfl (Subject.sound y) d t.conv.symm
    have w := z.move (Barrier.one j) (j := i) rfl
    rw [sh, ← inst, inst_ren_succ] at w
    exact ⟨_, w, NormalTelescope.applyConv g y t.conv.symm⟩
  | stop _ _ _ c =>
    cases eq
    exact (SortWitness.transferPi headNotProduct c.symm .refl).elim
  | change c =>
    subst m
    have w := t.conv.symm.trans (Uniqueness.piParts c).1
    have x := atArrow ⟨_, y⟩ (.conv rfl (Subject.sound y)
      (Subject.sound (arrowSorted (valid y))) w)
    have r := Has.app (B := result i o) g x
    rw [resultInst] at r
    exact ⟨_, atResult v c p (Subject.sound x), r⟩

def Output (Γ : List Term) (i : Nat) (o m T : Term) :=
  ∃ V, Trace Γ i o T V ∧ R P Γ m V

theorem Output.finish (h : Output Γ i o m T) : ∃ V, Red T V ∧ R P Γ m V := by
  obtain ⟨_, k, y⟩ := h
  obtain ⟨_, g, j⟩ := k.conv.join
  exact ⟨_, g, .reduce rfl y j⟩

theorem Output.sort (h : Output Γ i o m s) : R P Γ m s := by
  obtain ⟨_, k, y⟩ := h.finish
  rwa [k.fromSort] at y

structure Images (Z Γ : List Term) (i : Nat) (o : Term) (σ : Nat → Term) : Prop where
  ordinary : MapTo P .ordinary Z Γ σ
  ready : Ready Γ i o
  get : ∀ {j A}, Lookup Z j A → Output Γ i o (σ j) (A.sub σ)

theorem Images.tail (h : Images (A :: Z) Γ i o σ) :
    Images Z Γ i o (NormalTelescope.tail σ) where
  ordinary := Regular.tail h.ordinary
  ready := h.ready
  get l := by
    have v := h.get (.succ l)
    rwa [sub_ren] at v

theorem Images.up (h : Images Z Γ i o σ) (x : R P Γ (A.sub σ) s) :
    Images (A :: Z) (A.sub σ :: Γ) (i+1) (sh o) (lift σ) where
  ordinary := extend h.ordinary (Subject.sound x)
  ready := h.ready.up x
  get l := by
    cases l with
    | zero => rw [sub_ren_succ]; exact ⟨_, .same, .start x⟩
    | succ l =>
      obtain ⟨_, t, y⟩ := h.get l
      rw [sub_ren_succ]
      exact ⟨_, t.up x, .wk y x⟩

end FrontierResearch.AppliedHole
