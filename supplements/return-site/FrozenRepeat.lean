import FrozenLocal

namespace FrontierResearch.Frozen
open Tm Regular
open NormalTelescope (applyConv)
open Uniqueness (piParts)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {G Γ Δ Z : List (Tm S)} {s t : S} {A B X Y T U V W F : Tm S}
  {u v a b c f g h n r x y z m : Tm S} {σ τ : Nat → Tm S} {i j l : Nat}
open Uniqueness (view)
open ResidualCall (Source Site call reflMap)
variable {H : Source S} {d M N : Tm S} {ρ : Nat → Nat} {p q o : S}

open ReturnSite (input lhs rhs argument first second actual place)
open FreshApplied (Fresh)
variable {e : S} {L : Tm S}
open NormalTelescope (Rules dummy dummySort)
open ReturnSite (slot useId guardAt readAt)

theorem Witness.context (h : Witness P e G) : Valid P .only G := by
  obtain ⟨Γ, _, _, _, l, _⟩ := h
  suffices ∀ {Δ}, Valid P .only (Δ ++ G) → Valid P .only G from this (valid l)
  intro Δ v
  induction Δ with
  | nil => exact v
  | cons _ _ i =>
    obtain ⟨_, f⟩ := ProductHead.previous (v.vars .zero)
    exact i (valid f)

theorem fromLocal (r : Rules P e) (v : Valid P .only (input e ++ G)) :
    From P G (ReturnSite.mark e) (input e) (lhs e) (var 0) (argument e) := by
  have f := SingleChange.longer v (first r)
  have y := (valid f).sorts r.ax
  have l := dummySort r f
  have w := ((valid l).extend l).sorts r.ax
  have k := Has.abs w (.prod l w (r.rule _))
  have a := Has.conv rfl (Subject.sound (SingleChange.longer v (actual r))) (Subject.sound f)
    (.symm (.red (place e).event.one.red))
  have j := ((((outside v).put (A := sort e) (Subject.sound f)).put (A := var 0) a).put
    (A := pi (dummy e (var 1)) (sort e)) (Subject.sound k)).put (A := sort e) (Subject.sound y)
  exact ⟨_, j, .refl, .refl, .refl⟩

theorem rebound (h : Witness P e G) (r : Rules P e) :
    Link P G (ReturnSite.mark e) (ReturnSite.mark e) ∧ ¬ Returns P G (ReturnSite.mark e) := by
  have v := SingleChange.concat (valid (first r)) h.context
  have t := SingleChange.longer v (ReturnSite.instanceCall r)
  have a := SingleChange.longer v (actual r)
  have f := SingleChange.longer v (first r)
  have n := noLocalAnswer h r
  have j := fromLocal r v
  exact ⟨⟨_, _, _, _, _, _, _, _, _, _, j, t, n, f, a, n, .refl, place e, .refl, n,
    ⟨_, .same, a⟩, reentry h r, rfl⟩, fun w => n (w j t)⟩

theorem stationary (h : Witness P e G) (r : Rules P e) :
    Chain P G (ReturnSite.mark e) := by
  have p := rebound h r
  exact ⟨fun _ => ReturnSite.mark e, rfl, fun _ => ⟨p.2, p.1⟩⟩

end FrontierResearch.Frozen
