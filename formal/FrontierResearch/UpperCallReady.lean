import FrontierResearch.UpperCallExtract

namespace FrontierResearch.UpperCall
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules)
open Spines (feed)
open FirstGap (Upper)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p s t : S} {A B X Y T W : Tm S}
  {a b c d f g h m r w x : Tm S} {args : List (Tm S)} {k l : Nat}

def tag (e : S) (W : Tm S) := pi W (sort e)
def probe (T : Tm S) (args : List (Tm S)) := tester 0 (sh T) (args.map sh)
def instanceOf (f : Tm S) (args : List (Tm S)) := app (var 0) (sh (feed f args))

theorem plugProbe (f : Tm S) (args : List (Tm S)) :
    (body 0 (args.map sh)).inst (sh f) = instanceOf f args := by
  rw [bodyInst, instanceOf, sh, sh, WrapTransfer.feedRen]

/-- In the body g occurs exactly once and k occurs exactly once.
    Both the domain and the ambient declaration are R-sorted. -/
structure Ready (P : Spec S) (e : S) (Γ : List (Tm S)) (s : S) (A B f a : Tm S)
    (args : List (Tm S)) (W : Tm S) : Prop extends Slot P Γ s A B f a args W where
  sorted : ∃ t, R P Γ W (sort t)
  typed : R P (sh (pi A B) :: tag e W :: Γ) (body 0 ((a :: args).map sh)) (sort e)

def Witness (P : Spec S) (e : S) :=
  ∃ Γ s A B X b Y c args W, Ready P e Γ s A B (lam X b) (lam Y c) args W

theorem witness (r : Rules P e) (ne : ¬ EP P) : Witness P e := by
  obtain ⟨Γ, s, A, B, X, b, Y, c, args, W, t, h, w⟩ := problem r ne
  have x := piSort r w
  have v := weaken x
  have p := moveList v h.spine
  obtain ⟨_, _, k, u, d⟩ :=
    bodyHandles (e := e) (.start x) p (.red .refl) (v.only h.prod) .refl .refl
  rw [u.fromSort] at d
  obtain ⟨_, g, rfl⟩ := bodyRed k
  cases g with
  | cons l m =>
    obtain ⟨_, _, rfl, _, _⟩ := Root.fromLam l
    exact ⟨_, _, _, _, _, _, _, _, _, _, h.move l m, ⟨_, w⟩, d⟩

theorem Ready.upper (r : Rules P e) (h : Ready P e Γ s A B f a args W) :
    Upper P (tag e W :: Γ) (probe (pi A B) (a :: args)) (pi (sh (pi A B)) (sort e)) := by
  obtain ⟨_, w⟩ := h.sorted
  have x := piSort r w
  have v := weaken x
  exact testerUpper r (.start x) (moveList v h.spine) (.red .refl) (v.only w)
    (v.only h.prod) (h.safe.move v)

end FrontierResearch.UpperCall
