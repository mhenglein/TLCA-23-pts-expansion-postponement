import FrontierResearch.PredicateHeadFork

namespace FrontierResearch.PredicateHead
open Tm Regular
open ContextStep (sh)
open NormalReturn (arr)
open ExtraArgument.Fixed (NF)
open TwinStream (Head)
open PredicateBinder (delay)
open ActualIdentity (ident)
open FixedPredicate (Track trackId factor)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {p t : S} {X Y T V W : Tm S}
  {u v a b d g h m n r w x : Tm S} {i j k l : Nat}

theorem delayTrack (j : Red W (arr Y Y)) :
    Track P Γ (delay W (ident Y)) W := by
  have g : Track P Γ (ident Y) W := fun h d => j.trans (trackId Y h d)
  have k : Track P Γ (ident W) (arr W W) := fun p d => trackId W p d
  unfold arr at k
  have u : Track P Γ ((var 0).inst (ident Y)) ((sh W).inst (ident Y)) := by
    rw [inst_ren_succ]
    exact fun p d => g p d
  intro m T h d
  have x := k.call (X := W) (b := var 0) .nil u h d
  rwa [inst_ren_succ] at x

theorem delayedHead (W Y : Tm S) (i : Nat) :
    Head (app (delay W (ident Y)) (var i)) (var i) :=
  .cons (.left .root) (.cons .root .nil)

theorem transfer (n : NF Y) (j : Red V W) (p : Red W (arr Y Y))
    (h : R P Γ g V) (v : Lookup Γ i Y)
    (k : Red (app (delay W (ident Y)) (var i)) m) (b : R P Γ m T) :
    R P Γ (app g (var i)) T := by
  obtain ⟨_, _, w, x, rfl | ⟨_, _, rfl, l⟩⟩ := Root.fromApp k
  · cases NF.var.frozen x
    obtain ⟨_, _, a, d, r⟩ := Pair.appInv b
    exact .reduce rfl (.app (.reduce rfl h (j.trans (delayTrack p w a))) d) r
  cases NF.var.frozen x
  have t : Red (ident Y) _ := factor (Head.cons .root .nil) w
  cases (NF.lam n NF.var).frozen t
  cases NF.var.frozen (m := var i) l
  have a := Has.app (Has.reduce rfl h (j.trans p)) ((valid h).vars v)
  rw [inst_ren_succ] at a
  exact .reduce rfl a (Pair.varInv b v)

end FrontierResearch.PredicateHead
