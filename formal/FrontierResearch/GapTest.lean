import FrontierResearch.FirstGap
import FrontierResearch.ColourConflictTest

namespace FrontierResearch.GapTest
open Tm Regular Spines Alternating GapTerm
section
open Delay (P star)
open Functions.Control (idStar body)

def L := pi star star
def X := app idStar star
def J := pi X star
def I := lam L (var 0)

private theorem ss : R P [] star star := .ax trivial
private theorem pl : R P [] L star := .prod ss (.wk ss ss) trivial
private theorem dl : R P [] idStar L := .abs (.start ss) pl

/-- The first lambda can consume the second by reducing its assigned
    domain. The argument cannot be given the initial binder itself. -/
theorem strict :
    Red J L ∧ R P [] (app (lam J body) idStar) star ∧ ¬ R P [] idStar J ∧
    Red (lam J body) (lam L body) ∧ R P [] (lam L body) (pi L star) ∧ R P [] idStar L := by
  have q : R P [] X star := .app (B := star) dl ss
  have j : R P [] J star := .prod q (.wk ss q) trivial
  have r : Red J L := .pi (.beta (b := var 0)) .refl
  have h : R P [J] (var 0) L := .reduce rfl (.start j) r
  have b : R P [J] body star := .app (B := star) h (.wk ss j)
  have f : R P [] (lam J body) (pi J star) := .abs b (.prod (u := ()) j (.wk ss j) trivial)
  have g : R P [L] body star := .app (B := star) (.start pl) (.wk ss pl)
  refine ⟨r, .app (B := star) (.reduce rfl f (.pi r .refl)) dl, ?_,
    .lam r .refl, .abs g (.prod (u := ()) pl (.wk ss pl) trivial), dl⟩
  intro bad
  obtain ⟨_, _, p, _, _⟩ := Repair.generation bad
  obtain ⟨_, _, e, w, _⟩ := p.pi_inv
  change pi X star = pi _ _ at e
  cases e
  cases w.fromSort

def Y := app I idStar
def T := pi L (pi L star)
def nonePool : Pool Unit := fun _ => False
def singletonAt (a : Tm Unit) := Pivotal.add nonePool ⟨[],a,L⟩

/-- Both occurrences require the added triple. The test uses the same
    requested ending type before and after replacement. -/
theorem twice :
    Spine P (usePool (singletonAt Y)) [] T [Y,Y] star ∧
    ¬ Spine P (usePool nonePool) [] T [Y,Y] star ∧
    Spine P (usePool (singletonAt idStar)) [] T [idStar,idStar] star ∧
    ∀ f, Red (feed f [Y,Y]) (feed f [idStar,idStar]) := by
  have t : R P [] (pi L star) star := .prod pl (.wk ss pl) trivial
  have p : R P [] T star := .prod pl (.wk t pl) trivial
  have any {a} (l : R P [] a L) :
      Spine P (usePool (singletonAt a)) [] T [a,a] star :=
    .cons (.red .refl) (Subject.sound p) (Subject.sound l) (.inr rfl)
      (.cons (.red .refl) (Subject.sound t) (Subject.sound l) (.inr rfl) (.nil (.red .refl)))
  have i : R P [] I (pi L L) := .abs (.start pl) (.prod (u := ()) pl (.wk pl pl) trivial)
  have r : Red Y idStar := .beta (b := var 0)
  refine ⟨any (.app (B := L) i dl), ?_, any dl, fun _ => .app (.app .refl r) r⟩
  intro h
  cases h with
  | cons _ _ _ k => exact k

/-- Identifying the two free variables does not create a lambda. -/
theorem identified :
    Stuck ((app (var 0) (var 1) : Tm Unit).ren (fun _ => 0)) ∧
    ¬ ∃ A b, Red ((app (var 0) (var 1) : Tm Unit).ren (fun _ => 0)) (lam A b) := by
  have no : Stuck (app (var 0) (var 1) : Tm Unit) := by
    intro A b h
    obtain ⟨_, _, k, _, e | ⟨_, _, rfl, _⟩⟩ := Root.fromApp h
    · cases e
    · have v := k.preserve (Q := fun z => z = var 0)
        (by rintro _ _ rfl u; cases u <;> rfl) rfl
      cases v
  have g : Stuck ((app (var 0) (var 1) : Tm Unit).ren (fun _ => 0)) := by
    intro _ _ r
    obtain ⟨_, _, q⟩ := reflect r
    exact no q
  exact ⟨g, fun ⟨_, _, q⟩ => g q⟩
end

section
open ColourConflictTest (P G F b a)
open FirstGap (Upper Lower)

/-- The matched typing and even two upper memberships do not imply
    failure. This pair runs the supplied lambda on a real argument. -/
theorem succeeds :
    Upper P [] F (pi G b) ∧ Upper P [] ColourConflictTest.L G ∧ R P [] (app F ColourConflictTest.L) b ∧
    R P [] (app ColourConflictTest.L a) b ∧ Test P (Lower P) [] (app ColourConflictTest.L a) b ∧ ¬ FirstGap.Pair P := by
  have ep := ColourConflictTest.ep
  obtain ⟨l, f, k, _, _⟩ := ColourConflictTest.differentUses
  have j : R P [] (app ColourConflictTest.L a) b := .app (B := b) l (.ax trivial)
  have sortF : D P [] (pi G b) b := .prod (Subject.sound ColourConflictTest.both.1)
    (.wk (.ax trivial) (Subject.sound ColourConflictTest.both.1)) ⟨by decide,rfl⟩
  have safe {m T} (h : R P [] m T) : Safe P (Lower P) [] m T := by
    intro Δ ρ w args U path
    exact (Spines.necessary ep).reflect (Subject.sound h) w (path.mono (fun z => (openLow P z).1))
  exact ⟨⟨Subject.sound f, ⟨_,sortF⟩, safe f⟩,
    ⟨Subject.sound l, ⟨_, Subject.sound ColourConflictTest.both.2⟩, safe l⟩, k, j,
    (safe j).here (valid j), (FirstGap.criterion P).mp ep⟩
end

end FrontierResearch.GapTest
