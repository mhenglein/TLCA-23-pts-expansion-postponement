import FrontierResearch.FixedPredicateTrack

namespace FrontierResearch.FixedPredicate
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalReturn (arr)
open ActualIdentity (ident)
open TwinStream (Head)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p s t : S}
  {A X U F f g b a d n : Tm S} {i l : Nat}

def twoArgs (f A F : Tm S) := app (app f A) F
def useAt (f A F s : Tm S) := app (twoArgs f A F) s

def still (f : Tm S) := ∀ {X b}, ¬ Red f (lam X b)

theorem varStill (i : Nat) : still (var i : Tm S) := by
  intro X b r
  cases NF.var.frozen r

theorem still.app (h : still f) (a : Tm S) : still (app f a) := by
  intro X b r
  obtain ⟨_, _, p, _, u⟩ := Root.fromApp r
  rcases u with e|⟨_, _, rfl, _⟩
  · cases e
  · exact h p

theorem still.ofHead (h : Head f g) (v : still g) : still f :=
  fun t => v (factor h t)

def given (e : S) (A : Tm S) :=
  lam (predTy e A) (ident (plain (sh A) (var 0)))

def givenTy (e : S) (A : Tm S) :=
  pi (predTy e A) (arr (plain (sh A) (var 0)) (plain (sh A) (var 0)))

theorem first (e : S) (A : Tm S) : Head (app (actual e) A) (given e A) := by
  refine .cons .root ?_
  simp only [inst, sub, ident, plainSub, lift, single]
  exact .nil

theorem second (e : S) (A F : Tm S) : Head (twoArgs (actual e) A F) (ident (plain A F)) := by
  apply ((first e A).left F).trans
  refine .cons .root ?_
  simp only [inst, sub, ident, plainSub]
  rw [← inst, inst_ren_succ]
  exact .nil

theorem third (e : S) (A F a : Tm S) : Head (useAt (actual e) A F a) a :=
  ((second e A F).left a).trans (.cons .root .nil)

theorem trackFixed (e : S) : Track P Γ (actual e) (new e) :=
  abstraction fun _ => abstraction fun _ => trackId _

theorem trackFirst (e : S) (A : Tm S) :
    Track P Γ (app (actual e) A) (givenTy e A) := by
  have t : Track P Γ (given e A) (givenTy e A) := abstraction fun _ => trackId _
  have h := Track.call (trackFixed (P := P) (Γ := Γ) e) (a := A) .nil
  simp only [inst, sub, ident, NormalTelescope.arrSub, plainSub, lift, single] at h
  intro n U l d
  exact h t l d

theorem trackSecond (e : S) (A F : Tm S) :
    Track P Γ (twoArgs (actual e) A F) (arr (plain A F) (plain A F)) := by
  have h := Track.call (trackFirst (P := P) (Γ := Γ) e A) (a := F) (first e A)
  simp only [inst, sub, ident, NormalTelescope.arrSub, plainSub] at h
  rw [← inst, inst_ren_succ] at h
  intro n U l d
  exact h (trackId _) l d

theorem trackThird (e : S) (v : Track P Γ a (plain A F)) :
    Track P Γ (useAt (actual e) A F a) (plain A F) := by
  have h := Track.call (trackSecond (P := P) (Γ := Γ) e A F) (a := a) (second e A F)
  rw [inst_ren_succ] at h
  intro n U l d
  exact h v l d

end FrontierResearch.FixedPredicate
