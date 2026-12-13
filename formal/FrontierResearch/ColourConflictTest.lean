import FrontierResearch.RuleColour
import FrontierResearch.SortColour

namespace FrontierResearch.ColourConflictTest
open Tm Regular TypeChange ColourConflict

/-- Both sorts have both sorts as axiom targets. -/
def P : Spec Bool where
  ax _ _ := True
  rule s t u := s ≠ u ∧ t = u

theorem productRules : Alternates P id := fun _ _ _ r => r
theorem ep : EP P := RuleColour.postponement productRules

private theorem st : P.rule false true true := ⟨by decide, rfl⟩
private theorem ts : P.rule true false false := ⟨by decide, rfl⟩

theorem noOldColour : ¬ ∃ c, SortColour.Rules P c := by
  rintro ⟨c, h⟩
  exact (h.rule st).1 (h.ax (s := false) trivial trivial)

def a := sort false
def b := sort true
def G := pi a b
def Y := app (lam b G) b
def L := lam a b
def F := lam G (app (var 0) a)

private theorem aa : R P [] a a := .ax trivial
private theorem ab : R P [] a b := .ax trivial
private theorem ba : R P [] b a := .ax trivial
private theorem bb : R P [] b b := .ax trivial

theorem both : R P [] G a ∧ R P [] G b :=
  ⟨.prod ab (.wk ba ab) ts, .prod aa (.wk bb aa) st⟩

/-- A reducible subject admitting both colours. Its common tree is G. -/
theorem conflict : R P [] Y a ∧ R P [] Y b ∧ Y ≠ G ∧ Red Y G ∧ Tree G := by
  have p : R P [] (pi b a) a := .prod bb (.wk aa bb) ts
  have q : R P [] (pi b b) b := .prod ba (.wk bb ba) st
  have f : R P [] (lam b G) (pi b a) := .abs (.wk both.1 bb) p
  have g : R P [] (lam b G) (pi b b) := .abs (.wk both.2 ba) q
  exact ⟨.app (B := a) f bb, .app (B := b) g bb, (by intro e; cases e),
    .beta (b := G), .node .leaf .leaf⟩

/-- Use G:b for the argument lambda and G:a for the domain of F.
    The body calls the supplied argument. -/
theorem differentUses :
    R P [] L G ∧ R P [] F (pi G b) ∧ R P [] (app F L) b ∧
    Red (app F L) (app L a) ∧ Red (app L a) b := by
  have l : R P [] L G := .abs (.wk bb aa) both.2
  have p : R P [] (pi G b) b := .prod both.1 (.wk bb both.1) st
  have f : R P [] F (pi G b) :=
    .abs (.app (B := b) (.start both.1) (.wk aa both.1)) p
  exact ⟨l, f, .app (B := b) f l, .beta (b := app (var 0) a), .beta (b := b)⟩

theorem diagonal {S : Type _} {Q : Spec S} {s t : S} (h : Q.rule s t s)
    (c : S → Bool) : ¬ Alternates Q c := fun r => (r h).1 rfl

/-- Without the product restriction an open product can have sorts of
    distinct colours but no tree reduct. Its codomain is a variable. -/
def extra : Spec Bool where
  ax _ _ := True
  rule _ _ _ := True

def openType : Tm Bool := pi a (var 1)

theorem limit :
    D extra [a] openType a ∧ D extra [a] openType b ∧ ¬ Ends openType := by
  have d : D extra [] a a := .ax trivial
  have e : D extra [a] a a := .wk d d
  have w : D extra [a, a] (var 1) a := .wk (.start d) e
  refine ⟨.prod e w trivial, .prod e w trivial, ?_⟩
  rintro ⟨_, r, t⟩
  obtain ⟨_, _, rfl, _, k⟩ := r.pi_inv
  have f := k.preserve (Q := fun z => z = var 1) (by rintro _ _ rfl j; cases j; rfl) rfl
  subst_vars
  cases t with
  | node _ v => cases v

end FrontierResearch.ColourConflictTest
