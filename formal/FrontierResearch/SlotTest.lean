import FrontierResearch.Slot
import FrontierResearch.DiagonalTest

namespace FrontierResearch.SlotTest
open Tm Regular Slot Saturation
open Delay (P star)
abbrev Term := Tm Unit

/-- Both family arguments from the previous controls have product bodies of sort ★. -/
theorem families :
    R P [] DiagonalTest.G DiagonalTest.fam ∧
    R P [] (lam star DiagonalTest.Y) DiagonalTest.fam := by
  have v : Valid P .only [] := valid (Has.ax (P := P) (s := ()) (t := ()) trivial)
  exact ⟨Certify.sound (k := 20) v rfl, Certify.sound (k := 12) v rfl⟩

-- In A:★, b:A, F:(ΠX:★. X → ★), take U = A → ΠX:★.Πx:X. F X x.
def family : Term := pi star (pi (var 0) star)
def U : Term := pi (var 2) (pi star (pi (var 0) (app (app (var 3) (var 1)) (var 0))))
def tailType : Term := pi family (pi U star)
def K : Term := pi star (pi (var 0) tailType)
def G : Term := lam star (lam (var 0) tailType)
def inputs : List Term := [K, var 0, G]
def instanceCall := app (Spines.feed (var 0) inputs) (lam K (var 0))
def context := [U, family, var 0, star]
def short := app (app (app (var 0) (var 2)) (U.ren Nat.succ)) (var 0)

/-- With f:K the call f K f G (λz:K.z) accepts the identity. -/
theorem concrete : R P [] K star ∧ R P [K] instanceCall star := by
  have k : R P [] K star := Certify.certificate (k := 18) rfl
  exact ⟨k, Certify.sound (k := 26) ((valid k).extend k) rfl⟩

/-- Two earlier arguments do allow u b U u in the open context. -/
theorem shorter :
    R P context short (app (app (var 1) (U.ren Nat.succ)) (var 0)) := by
  have s : R P [] star star := .ax trivial
  have a : R P [star] (var 0) star := .start s
  have v := (valid a).extend a
  have r : R P [var 0, star] family star := Certify.sound (k := 8) v rfl
  have u : R P [family, var 0, star] U star := Certify.sound (k := 12) (v.extend r) rfl
  exact Certify.sound (k := 18) ((v.extend r).extend u) rfl

private def Normal (T : Term) := ∀ {m}, Red T m → m = T

private theorem variableN (i : Nat) : Normal (var i) := by
  intro m p
  apply p.preserve (Q := fun v => v = var i) _ rfl
  rintro _ _ rfl q
  cases q; rfl

private theorem appN {i} {f a : Term} (e : AtHead i f) (h : Normal f) (k : Normal a) :
    Normal (app f a) := by
  intro m p
  obtain ⟨_, _, x, y, r⟩ := Root.fromApp p
  cases h x
  cases k y
  rcases r with rfl | ⟨_, _, eq, _⟩
  · rfl
  · subst f; cases e

private theorem piN {A B : Term} (h : Normal A) (k : Normal B) : Normal (pi A B) := by
  intro m p
  obtain ⟨_, _, rfl, r, q⟩ := p.pi_inv
  rw [h r, k q]

private theorem fixed : Normal U :=
  piN (variableN _) (piN (fun p => p.fromSort) (piN (variableN _)
    (appN (.app .var) (appN .var (variableN _) (variableN _)) (variableN _))))

/-- At the aligned length no four earlier arguments work, even in D. -/
theorem longer (h a b c V : Term) :
    ¬ D P context (app (Spines.feed (var 0) [h, a, b, c]) (var 0)) V := by
  have slot : At K inputs.length U := .later (.later (.later .here))
  have l : Lookup [K] 0 K := .zero
  exact incompatible (Δ := []) (Ξ := [family, var 0, star]) (b := h) (rest := [a,b,c])
    slot l (Subject.sound concrete.2) rfl .refl fixed

end FrontierResearch.SlotTest
