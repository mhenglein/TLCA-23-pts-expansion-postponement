import FrontierResearch.ActualIdentityFinal
import FrontierResearch.TwoActualIterate

namespace FrontierResearch.SoleRedex
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules Tel Supply prod feed tail closedRen closeProd anywhere)
open ContextStep (sh underOne)
open HeadCall (CanType)
open SingleChange (SomeSort)
open ActualIdentity (Cut)
open Erasing (One)
universe u
variable {S : Type u} {P : Spec S} {e p q : S} {Γ Z : List (Tm S)}
  {E A B X Y m b a n T U : Tm S} {σ : Nat → Tm S}

/-- The supplied arguments appear unchanged under a fresh binder. -/
def body (Z : List (Tm S)) (σ : Nat → Tm S) :=
  feed Z (fun i => sh (σ i)) (var 0)

def probe (Z : List (Tm S)) (E : Tm S) (σ : Nat → Tm S) :=
  lam (prod Z E) (body Z σ)

/-- Every type of the probe requires sorting some reduct of the
    specialized result. There is no restriction on the returned type. -/
theorem read (x : R P [] (prod Z E) (sort e)) (v : Valid P .only Γ)
    (h : CanType P Γ (probe Z E σ)) : SomeSort P Γ (E.sub σ) := by
  obtain ⟨_, t⟩ := h
  obtain ⟨B, _, _, w, f⟩ := Repair.generation t
  obtain ⟨_, _, _, j, _⟩ := Pair.form f
  have l : Lookup (prod Z E :: Γ) 0 (prod Z E) := by
    have k : Lookup (prod Z E :: Γ) 0 (sh (prod Z E)) := .zero
    rwa [sh, closedRen x] at k
  have d := NormalTelescope.principalClosed (σ := fun i => sh (σ i)) x l w
  have g : Red (sh (E.sub σ)) B := by rw [sh, ren_sub]; exact d
  obtain ⟨_, r, y⟩ := NormalTelescope.strip v g j
  exact ⟨_, _, r, y⟩

/-- Conversely a sorted reduct, even at another sort, suffices for
    a lambda introduction with a sorted assigned type. -/
theorem write (r : Rules P e) (x : R P [] (prod Z E) (sort e))
    (d : Supply P Z Γ σ) (h : SomeSort P Γ (E.sub σ)) :
    ∃ T, R P Γ (probe Z E σ) T ∧ R P Γ T (sort e) := by
  obtain ⟨_, _, k, u⟩ := h
  have f := anywhere x d.valid
  have i : R P (prod Z E :: Γ) (var 0) (prod Z E) := by
    have w := Has.start f
    rw [closedRen x] at w
    exact w
  have j := (d.up f).use x i
  have l := k.ren Nat.succ
  rw [ren_sub] at l
  have y := Has.prod f (.wk u f) (r.left _)
  exact ⟨_, .abs (.reduce rfl j l) y, y⟩

theorem probeIff (r : Rules P e) (x : R P [] (prod Z E) (sort e))
    (d : Supply P Z Γ σ) :
    CanType P Γ (probe Z E σ) ↔ SomeSort P Γ (E.sub σ) := by
  refine ⟨read x d.valid, fun y => ?_⟩
  obtain ⟨_, w, _⟩ := write r x d y
  exact ⟨_, w⟩

def box (e : S) (E : Tm S) := pi E (sort e)

theorem enclose (r : Rules P e) (x : R P Γ E (sort p)) :
    R P Γ (box e E) (sort e) :=
  .prod x (((valid x).extend x).sorts r.ax) (r.rule _)

theorem unbox (h : SomeSort P Γ (box e E)) : SomeSort P Γ E := by
  obtain ⟨_, _, k, u⟩ := h
  obtain ⟨_, _, rfl, l, _⟩ := k.pi_inv
  obtain ⟨_, _, x, _, _⟩ := Pair.form u
  exact ⟨_, _, l, x⟩

def copy (A B : Tm S) := app (sh (lam A B)) (var 0)

theorem copySorted (r : Rules P e) (y : R P Γ A (sort p)) (x : R P (A :: Γ) B (sort e)) :
    R P (A :: Γ) (copy A B) (sort e) :=
  ContextInput.fresh (B := sort e) y (.abs x (.prod y ((valid x).sorts r.ax) (r.rule _)))

theorem copyCut (y : NF A) (x : NF B) : Cut (copy A B) B := by
  have d := Cut.root (i := 0) (y.ren Nat.succ) (x.ren (under Nat.succ))
  rw [ContextStep.cancel] at d
  exact d

theorem packCut (z : Tel P Z) (h : Cut X Y) : Cut (prod Z X) (prod Z Y) := by
  induction z generalizing X Y with
  | nil => exact h
  | cons _ a _ i => exact i (.right a h)


/-- The induction hypothesis sorts a reduct of the whole product,
    so the body and domain are available in the same context. -/
theorem before (r : Rules P e) (d : Supply P (A :: Z) Γ σ)
    (h : SomeSort P Γ ((pi A (box e E)).sub (tail σ))) :
    SomeSort P Γ ((copy A (box e E)).sub σ) := by
  obtain ⟨_, _, k, u⟩ := h
  rw [sub, box, sub] at k
  obtain ⟨X, _, rfl, l, j⟩ := k.pi_inv
  obtain ⟨M, _, rfl, a, _⟩ := j.pi_inv
  obtain ⟨_, _, x, b, _⟩ := Pair.form u
  obtain ⟨_, _, y, _, _⟩ := Pair.form b
  have t := enclose r y
  have f := Has.abs t (Has.prod x ((valid t).sorts r.ax) (r.rule _))
  obtain ⟨_, g, c⟩ := d.get (.zero (A := A))
  rw [sub_ren] at c
  have v := NormalTelescope.applyConv (B := sort e) f g (c.trans (.red l))
  refine ⟨_, e, ?_, v⟩
  rw [copy, sub, sh, sub_ren, sub, box, sub]
  exact .app (.lam l (.pi a .refl)) .refl

/-- A single contraction in the annotation. The domain on each side
    is closed and sorted. The whole contractum is in normal form. -/
structure Step (P : Spec S) (e : S) (X Y b : Tm S) : Prop where
  left : R P [] X (sort e)
  right : R P [] Y (sort e)
  cut : Cut X Y
  normal : NF Y
  stable : NF b

theorem Step.one (h : Step P e X Y b) : One (lam X b) (lam Y b) :=
  .ann h.cut.one

theorem Step.unique (h : Step P e X Y b) (j : One (lam X b) m) : m = lam Y b := by
  cases j with
  | ann k => rw [h.cut.unique k]
  | body k => exact (ActualIdentity.noStep h.stable k).elim

theorem Step.nf (h : Step P e X Y b) : NF (lam Y b) := .lam h.normal h.stable

/-- The test uses only one exact target context. -/
def Test (P : Spec S) (e : S) (Γ : List (Tm S)) :=
  ∀ ⦃X Y b T⦄, Step P e X Y b → R P Γ (lam X b) T → R P Γ T (sort e) →
    CanType P Γ (lam Y b)

def SpecializesAt (P : Spec S) (e : S) (Γ : List (Tm S)) :=
  ∀ ⦃Z E σ⦄, Tel P Z → R P Z E (sort e) → NF E → Supply P Z Γ σ →
    SomeSort P Γ (E.sub σ)

/-- Restrict the implication to the exact family used in the induction. -/
def Copies (P : Spec S) (e : S) (Γ : List (Tm S)) :=
  ∀ ⦃Z A E σ⦄, Tel P (A :: Z) → R P (A :: Z) E (sort e) → NF E →
    Supply P (A :: Z) Γ σ →
    CanType P Γ (probe (A :: Z) (copy A (box e E)) σ) →
    CanType P Γ (probe (A :: Z) (box e E) σ)

theorem ofCopies (r : Rules P e) (h : Copies P e Γ) : SpecializesAt P e Γ := by
  intro Z E σ z x u d
  induction z generalizing E σ with
  | nil =>
    rw [NormalTelescope.closed x]
    exact ⟨_, _, .refl, anywhere x d.valid⟩
  | @cons Z A p z a y ih =>
    have t := enclose r x
    have smaller := ih (.prod y t (r.rule _)) (.pi a (.pi u .sort)) d.older
    have j := Tel.cons z a y
    have f := closeProd r j (copySorted r y t)
    have g := closeProd r j t
    obtain ⟨_, k, _⟩ := write r f d (before r d smaller)
    exact unbox (read (σ := σ) g d.valid (h j x u d ⟨_, k⟩))

theorem toCopies (r : Rules P e) (h : Test P e Γ) : Copies P e Γ := by
  intro Z A E σ j x u d init
  cases j with
  | cons z a y =>
    have j := Tel.cons z a y
    have t := enclose r x
    have w : NF (box e E) := .pi u .sort
    have f := closeProd r j (copySorted r y t)
    have g := closeProd r j t
    have s : Step P e (prod (A :: Z) (copy A (box e E))) (prod (A :: Z) (box e E))
        (body (A :: Z) σ) :=
      ⟨f, g, packCut j (copyCut a w), j.normalProd w, ((d.up (anywhere g d.valid)).neutral 0).1⟩
    obtain ⟨_, k, l⟩ := write r f d (read f d.valid init)
    exact h s k l

theorem specializes (r : Rules P e) (h : Test P e Γ) : SpecializesAt P e Γ :=
  ofCopies r (toCopies r h)

theorem necessary (ep : EP P) : Test P e Γ := by
  intro X Y b T s d _
  obtain ⟨_, _, w⟩ := Repair.drop (ep _ _ _
    (Subject.reduction (Subject.sound d) s.one.red))
  exact ⟨_, w⟩

theorem Step.only (h : Step P e X Y b) (j : Red (lam X b) n) :
    n = lam X b ∨ n = lam Y b := by
  refine Erasing.iterate (G := fun v => v = lam X b ∨ v = lam Y b) ?_ j (.inl rfl)
  intro u v k w
  rcases w with rfl | rfl
  · exact .inr (h.unique k)
  · exact (ActualIdentity.noStep h.nf k).elim

theorem Step.dev (h : Step P e X Y b) : FrontierResearch.dev (lam X b) = lam Y b :=
  (h.nf.frozen (Par.lam h.cut.parallel (Par.id b)).triangle.red)

open NormalTelescope (system)

theorem universal : (∀ (I : Type u) (Q : Spec I), EP Q) ↔ ∀ Γ, Test system none Γ :=
  ⟨fun h _ => necessary (NormalTelescope.systemEP h), fun h =>
    NormalTelescope.universalSpecializes.mpr
      (fun {_ Γ _ _} z x n d => specializes NormalTelescope.rules (h Γ) z x n d)⟩

theorem single : EP Delay.P ↔ ∀ Γ, Test Delay.P () Γ :=
  ⟨fun h _ => necessary h, fun h => NormalTelescope.singleSpecializes.mpr
    (fun {_ Γ _ _} z x n d => specializes NormalTelescope.starRules (h Γ) z x n d)⟩

theorem copiesOf (r : Rules P e) (h : SpecializesAt P e Γ) : Copies P e Γ := by
  intro Z A E σ z x u d _
  have y := enclose r x
  exact (probeIff r (closeProd r z y) d).mpr (h z y (.pi u .sort) d)

theorem copiesIff (r : Rules P e) : Copies P e Γ ↔ SpecializesAt P e Γ :=
  ⟨ofCopies r, copiesOf r⟩

theorem closed (r : Rules P e) : Copies P e [] ↔ NormalTelescope.ClosedSpecializes P e :=
  ⟨fun h {_ _ _} z x v d => ofCopies r h z x v d, fun h => copiesOf r (fun _ _ _ z x v d => h z x v d)⟩

theorem six (r : Rules P e) (lo : Nat) : Copies P e [] ↔ TwoActual.Six P e lo :=
  (closed r).trans (TwoActual.sixth r lo)

end FrontierResearch.SoleRedex
