import FrontierResearch.Binary

namespace FrontierResearch.MarkChecks
open Tm Regular Marks Decoration MarkedEP
universe u
variable {S : Type u} {P : Spec S}

/-- Only cofinally many choices of product codomain need certificates.
    The subject given to the main induction need not normalize. -/
def Products (P : Spec S) : Prop :=
  ∀ {Γ A B C s}, R P Γ (pi A B) (sort s) → Red B C →
    ∃ E t k, Red C E ∧ Tag P Γ (pi A E) (sort t) k ∧ SN k

theorem ofProducts (c : Products P) : EP P := by
  apply Repair.sufficient
  intro Γ A B C s d r
  obtain ⟨E, t, k, p, g, h⟩ := c d r
  exact ⟨E, t, p, Repair.exactSort (infer g h (valid d))⟩

namespace Control

def s : Raw Unit := sort (some ())
def star : Tm Unit := sort ()
def Y : Tm Unit := app (lam star (var 0)) star
def K : Raw Unit := app (lam s (keep (var 0) s)) s
def F : Raw Unit := lam s (keep (var 1) K)

private theorem snVar (i : Nat) : SN (var i : Raw Unit) := by
  constructor; intro y e; cases e

private theorem snSort : SN s := by
  constructor; intro y e; cases e

private theorem snKeep {x y : Raw S} (p : SN x) (q : SN y) : SN (keep x y) := by
  induction p generalizing y with
  | intro x a i =>
    induction q with
    | intro y b j =>
      constructor
      intro z e
      cases e with
      | drop => exact Acc.intro _ a
      | arg r => exact j _ r
      | fn r =>
        cases r with
        | arg h => exact i _ h (Acc.intro _ b)
        | fn h => cases h

private theorem snK : SN K := by
  have h : SN (app (lam s (var 0)) s) := by
    constructor; intro y e
    cases e with
    | beta => exact snSort
    | arg t => cases t
    | fn t =>
      cases t with
      | ann g | body g => cases g
  constructor; intro y e
  cases e with
  | beta => exact snKeep snSort snSort
  | arg t => cases t
  | fn t =>
    cases t with
    | ann u => cases u
    | body u =>
      cases u with
      | drop => exact h
      | arg r => cases r
      | fn r =>
        cases r with
        | arg t | fn t => cases t

private theorem snF : SN F := by
  have helper : ∀ {x : Raw Unit}, SN x → SN (lam s x) := by
    intro x g
    induction g with
    | intro x _ i =>
      constructor; intro y e
      cases e with
      | ann r => cases r
      | body r => exact i _ r
  exact helper (snKeep (snVar _) snK)

/-- In context y:★ the ordinary proof inflates the body type of λx:★.y
    to Y. A reduction of K is needed to witness its reduced codomain. -/
theorem exampleTag :
    Tag Delay.P [star] (lam star (var 1)) (pi star Y) F ∧ SN F ∧ Steps K s := by
  have t : D Delay.P [] star star := .ax trivial
  have a : Tag Delay.P [star] star star s := .srt (.wk t t)
  have v := Has.wk t t
  have g : Tag Delay.P [star, star] star star s := .srt (.wk v v)
  have d := Has.wk v v
  have j : Tag Delay.P [star, star, star] star star s := .srt (.wk d d)
  have b : Tag Delay.P [star, star, star] (var 0) star (var 0) := .atom (.start d)
  have k : Tag Delay.P [star, star] Y star K :=
    .app (B := star) (.abs (u := ()) g b j trivial) g
  have h : Tag Delay.P [star, star] (var 1) star (var 1) := .atom (.wk (.start t) v)
  have f := Tag.conv h (forget k) (.symm (.red (show Red Y star from .beta)))
  exact ⟨.abs (u := ()) a f k trivial, snF, .cons .beta (.cons .drop .refl)⟩

theorem exampleOutput :
    Repair.Infer Delay.P [star] (lam star (var 1)) (pi star Y) := by
  have t : R Delay.P [] star star := .ax trivial
  exact infer exampleTag.1 exampleTag.2.1 ((valid t).extend t)

/-- Villatoro, Example 2.2. A raw marker may project to a sort even
    though its discarded argument can reproduce the whole computation. -/
def d : Raw Unit := lam s (keep s (app (var 0) (var 0)))
def w := app d d

theorem discarded : Steps w s ∧ ¬ SN w := by
  have r : Step w (keep s w) := .beta
  refine ⟨.cons r (.cons .drop .refl), ?_⟩
  intro h
  have bad : keep s w ≠ keep s w := by
    apply descend (Q := fun x => x ≠ keep s w) (m := keep s w) (h.inv r)
    intro x sub e
    subst x
    exact sub w (keep s w) (.part .arg) (.cons r .refl) rfl
  exact bad rfl

end Control
end FrontierResearch.MarkChecks
