import FrozenStart
import ReturnRoot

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

open HeadCall (Recover)

/-- The source declaration and the actual variable's declaration
    are fixed closed terms. Only the surrounding context and the two
    inputs to the variable in the body may vary. -/
def Test (P : Spec S) (e : S) :=
  ∃ Γ L z T, let G := target e :: Γ
    let h := initialCall e L z
    let J := ReturnSite.mark e
    R P G h.term T ∧ ¬ Recover P G (h.body.inst h.arg) ∧
    Link P G h J ∧ Link P G J J ∧ Chain P G h ∧
    (∀ {V}, R P G h.arg V → V = target e) ∧
    (∀ {X Y H}, Red h.ann X → Site H X Y →
      H = J ∧ X = source e ∧ Y = target e)

theorem failed (h : Test P e) : ¬ EP P := by
  obtain ⟨_, _, _, _, x, n, _⟩ := h
  intro ep
  obtain ⟨_, _, t⟩ := Repair.drop (ep _ _ _ (Subject.reduction (Subject.sound x) .beta))
  exact n ⟨_, .refl, _, t⟩

theorem build (r : Rules P e) (l : R P Γ L (sort e)) (d : Red L U)
    (x : R P Γ z U) (no : ∀ ⦃v T s⦄, Red z v → R P Γ v T → R P Γ T (sort s) → False)
    (bad : ¬ Recover P (target e :: Γ) ((bodyAt e L z).inst (var 0))) : Test P e := by
  obtain ⟨_, b⟩ := before r l d x
  obtain ⟨p, q⟩ := rebound (extendWitness r l d x no) r
  have t := enter r l d x (fun u => bad ⟨_, .refl, u⟩)
  have v : ¬ Returns P (target e :: Γ) (initialCall e L z) := by
    intro u
    obtain ⟨_, _, y⟩ := (u (Γ := []) (.start (valid (Subject.sound b))) b).finish
    exact bad ⟨_, .refl, _, y⟩
  let c : Nat → Source S := fun i => if i = 0 then initialCall e L z else ReturnSite.mark e
  refine ⟨Γ, L, z, _, b, bad, t, p, ⟨c, rfl, ?_⟩, fun y => alone y, fun a k => onlyFirst a k⟩
  rintro (_ | _)
  · exact ⟨v, t⟩
  · exact ⟨q, p⟩

end FrontierResearch.Frozen
