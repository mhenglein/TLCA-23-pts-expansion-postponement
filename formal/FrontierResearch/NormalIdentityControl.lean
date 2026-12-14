import FrontierResearch.NormalIdentitySharp

namespace FrontierResearch.NormalIdentity.Control
open Tm Regular ContextStep
open Delay (P star)
open SortArgument (call five)

-- g : ★ → ★, I = (λz:★.★) ★. The unwrapped call has type ★ only.
def I : Tm Unit := app (lam star star) star
def G : Tm Unit := pi star star
abbrev Δ := [checker () I,G]

theorem mismatch :
    R P [G] I star ∧ Erasing.One I star ∧ R P [G] (call ()) star ∧
    ¬ R P [G] (call ()) I ∧ R P Δ (before () I) star ∧
    Erasing.One (before () I) (seven ()) ∧ R P Δ (seven ()) star := by
  have r : ContextInput.Rules P () := ⟨trivial,fun _ => trivial⟩
  have a : R P [] star star := .ax trivial
  have g : R P [] G star := .prod a (.wk a a) trivial
  have s : R P [G] star star := .wk a g
  have i : R P [G] I star :=
    .wk (.app (B := star) (.abs (.wk a a) g) a) g
  have v : R P [G] (call ()) star := .app (B := star) (.start g) s
  have y : R P [G] (five ()) G := .abs (.wk v s) (.wk g g)
  have p : R P [G] (family () I) star := .prod s (.wk i s) trivial
  have k : R P [G] (checker () I) star := .prod p (.wk s p) trivial
  have t : Red (family () I) G := .pi .refl .beta
  refine ⟨i,.beta,v,?_,prepare r i v .beta,step _ _,
    .app (B := star) (.reduce rfl (.start k) (.pi (t.ren Nat.succ) .refl)) (.wk y k)⟩
  intro bad
  obtain ⟨_,_,f,_,u⟩ := Pair.appInv bad
  obtain ⟨_,_,eq,_,b⟩ := (Pair.varInv f .zero).pi_inv
  cases eq
  cases b.fromSort
  cases u.fromSort

end FrontierResearch.NormalIdentity.Control
