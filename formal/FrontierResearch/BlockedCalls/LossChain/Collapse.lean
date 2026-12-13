import FrontierResearch.BlockedCalls.LossChain.Shape

namespace FrontierResearch.BlockedCalls.LossChain
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent

universe v
variable {Z : Type v} {p : Tm Z}

/-- Head products and the triggers inside both records ignore sort
    labels. Reflecting the triggers matters at the negative fields. -/
theorem Shape.book (k : Shape m p) (b : Book m) : Book p := by
  induction b generalizing p with
  | var => cases k; exact .var
  | sort => cases k; exact .sort
  | app _ _ u v => cases k with | app f a => exact .app (u f) (v a)
  | pi _ _ u v => cases k with | pi f a => exact .pi (u f) (v a)
  | lam _ _ _ _ u v req cod =>
    cases k with
    | lam l t =>
      refine .lam (u l) (v t) ?_ ?_
      · intro x w A B j
        cases w with
        | direct r =>
          obtain ⟨_,p,z⟩ := l.flip.head j
          cases z with
          | pi a b => exact req _ (.direct (t.flip.uses r)) _ _ p (.pi a.flip b.flip)
        | wrap r =>
          obtain ⟨_,h,c⟩ := t.flip.wrap r
          obtain ⟨_,p,z⟩ := c.head j
          cases z with
          | pi a b => exact req _ (.wrap h) _ _ p (.pi a.flip b.flip)
      · intro h D E r A B j
        obtain ⟨_,p,z⟩ := l.flip.head r
        cases z with
        | pi _ e =>
          obtain ⟨_,q,g⟩ := e.head j
          cases g with
          | pi a b => exact cod (t.flip.hit h) _ _ p _ _ q (.pi a.flip b.flip)

theorem Shape.fails (k : Shape m p) (f : Fails m) : Fails p := by
  obtain ⟨b,⟨_,_,t⟩,w⟩ := f
  obtain ⟨_,j,c⟩ := k.head t
  cases c with
  | pi _ _ =>
    refine ⟨k.book b,⟨_,_,j⟩,?_⟩
    rintro ⟨_,_,e,g⟩
    obtain ⟨_,h,z⟩ := k.flip.head e
    cases z with
    | pi a b => exact w ⟨_,_,h,(Shape.pi a b).book g⟩

open Collapse (paint erase instanceEq typing)

private theorem headErase (k : Head m n) : Head (erase m) (erase n) := by
  have st : ∀ {m n : Tm S}, WeakHead.Step m n → WeakHead.Step (erase m) (erase n) := by
    intro m n h
    induction h with
    | root => unfold erase; rw [instanceEq]; exact .root
    | left _ ih => exact .left ih
  induction k with
  | nil => exact .nil
  | cons h _ ih => exact .cons (st h) ih

private theorem feedErase (k : AtSupply L b Y m n) :
    AtSupply (erase L) (erase b) (erase Y) (erase m) (erase n) := by
  induction k with
  | root => unfold erase; rw [instanceEq]; exact .root
  | left _ ih => exact .left ih

private theorem splitErase (k : Split P Γ L b Y) :
    Split Delay.P (Γ.map erase) (erase L) (erase b) (erase Y) := by
  obtain ⟨_,d⟩ := k.typed
  obtain ⟨p,r,w⟩ := (painted () Y).fails ⟨k.supplied,k.ready,k.missing⟩
  refine ⟨⟨_,typing d⟩,(painted () b).hit k.trigger,p,r,w,(painted () _).book k.intact,?_⟩
  intro h
  apply k.lost
  apply (painted () _).flip.book
  rw [instanceEq]
  exact h

/-- Retain the very same redex on the path and the same failure. -/
theorem eraseLoss (k : Loss P Γ Y m) :
    Loss Delay.P (Γ.map erase) (erase Y) (erase m) := by
  obtain ⟨x,z,L,b,t,f,⟨_,_,q⟩,r,w,g⟩ := k
  exact ⟨_,_,_,_,headErase t,feedErase f,⟨_,_,headErase q⟩,(painted () x).book r,
    fun h => w ((painted () z).flip.book h),splitErase g⟩

theorem eraseRun (h : Run P Γ (Loss P Γ)) :
    Run Delay.P (Γ.map erase) (Loss Delay.P (Γ.map erase)) := by
  obtain ⟨W,⟨_,d⟩,w⟩ := h
  exact ⟨fun i => erase (W i),⟨_,typing d⟩,fun i => eraseLoss (w i)⟩

/-- The ★:★ question alone decides universal absence, at each
    universe of sort names. -/
theorem universal :
    (∀ Δ, ¬ Run Delay.P Δ (Loss Delay.P Δ)) ↔
      ∀ {S : Type u} (P : Spec S) (Γ : List (Tm S)), ¬ Run P Γ (Loss P Γ) := by
  constructor
  · exact fun h _ _ _ g => h _ (eraseRun g)
  intro h Δ w
  obtain ⟨Y,T,d,f⟩ := fixed.mp w
  let Q : Spec (ULift.{u} Unit) := ⟨fun _ _ => True,fun _ _ _ => True⟩
  have y := Collapse.intoSort (Q := Q) (ULift.up ()) trivial trivial d
  exact h Q _ (fixed.mpr ⟨_,_,y,(painted _ _).fails f⟩)

end FrontierResearch.BlockedCalls.LossChain
