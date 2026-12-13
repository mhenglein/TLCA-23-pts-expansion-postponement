import FrontierResearch.Decoration

namespace FrontierResearch.Jump
open Tm Decoration Marks
universe u
variable {S : Type u}

/-- Only the move out of a stored codomain can include reductions.
    Its two sorting derivations must use the same context and sort. -/
inductive Down (P : Spec S) : Raw S → Raw S → Prop
  | fn {f a} : Down P f (app f a)
  | arg {f a} : Down P a (app f a)
  | dom {A B} : Down P A (pi A B)
  | cod {A B} : Down P B (pi A B)
  | ann {L c E} : Down P L (lam L (keep c E))
  | body {L c E} : Down P c (lam L (keep c E))
  | stored {Γ A b B C L c E z p q u} :
      Tag P Γ A (sort p) L → Tag P (A :: Γ) b B c →
      Tag P (A :: Γ) B (sort q) E → P.rule p q u →
      Red B C → Steps E z → Tag P (A :: Γ) C (sort q) z →
      Down P z (lam L (keep c E))

def Covered (P : Spec S) : Prop :=
  ∀ {Γ m T}, D P Γ m T → ∃ x, Tag P Γ m T x ∧ Acc (Down P) x

theorem accessible {P : Spec S} {x : Raw S} (sn : SN x) : Acc (Down P) x := by
  apply descend (Q := Acc (Down P)) sn
  intro d sub
  constructor
  intro z h
  cases h with
  | fn => exact sub _ _ (.part .fn) .refl
  | arg => exact sub _ _ (.part .arg) .refl
  | dom => exact sub _ _ (.part .dom) .refl
  | cod => exact sub _ _ (.part .cod) .refl
  | ann => exact sub _ _ (.part .ann) .refl
  | body => exact sub _ _ (.more (.more (.part .arg) .fn) .body) .refl
  | stored _ _ _ _ _ q _ => exact sub _ _ (.more (.part .arg) .body) q

end FrontierResearch.Jump
