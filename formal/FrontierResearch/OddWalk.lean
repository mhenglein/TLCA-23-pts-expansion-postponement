import FrontierResearch.Pivotal

namespace FrontierResearch.OddWalk
open Alternating Pivotal
universe u
variable {S : Type u} {P : Spec S} {x y z : Node S} {b d : Bool}

def Adj (P : Spec S) (x y : Node S) := Edge P x y ∨ Edge P y x

/-- The bit is the parity of the number of steps. Each step may
    traverse the dependency in either direction. -/
inductive Walk (P : Spec S) : Node S → Node S → Bool → Prop where
  | nil {x : Node S} : Walk P x x false
  | cons {x y z : Node S} {b : Bool} : Adj P x y → Walk P y z b → Walk P x z (!b)

theorem flip (a : Adj P x y) : Adj P y x := Or.symm a

theorem append (p : Walk P x y b) (q : Walk P y z d) : Walk P x z (b ^^ d) := by
  induction p with
  | nil => simpa using q
  | @cons x y w b a _ ih =>
    have e : ((!b) ^^ d) = !(b ^^ d) := by cases b <;> cases d <;> rfl
    rw [e]
    exact .cons a (ih q)

theorem back (p : Walk P x y b) : Walk P y x b := by
  induction p with
  | nil => exact .nil
  | @cons x y z b a _ ih =>
    have e : (!b) = (b ^^ true) := by cases b <;> rfl
    rw [e]
    exact append ih (.cons (flip a) .nil)

def Related (P : Spec S) (x y : Node S) := ∃ b, Walk P x y b

private theorem inhabited (P : Spec S) (x : Node S) : ∃ y, Related P x y :=
  ⟨x, false, .nil⟩

noncomputable def base (P : Spec S) (x : Node S) : Node S :=
  Classical.choose (inhabited P x)

private theorem same (a : Adj P x y) : base P x = base P y := by
  have e : Related P x = Related P y := by
    funext z
    apply propext
    constructor
    · rintro ⟨_, q⟩
      exact ⟨_, .cons (flip a) q⟩
    · rintro ⟨_, q⟩
      exact ⟨_, .cons a q⟩
  unfold base
  exact chooseSame e (inhabited P x) (inhabited P y)
where
  chooseSame {f g : Node S → Prop} (e : f = g) (u : ∃ x, f x) (v : ∃ x, g x) :
      Classical.choose u = Classical.choose v := by cases e; rfl

noncomputable def paint (P : Spec S) (x : Node S) :=
  Classical.choose (show Related P x (base P x) from Classical.choose_spec (inhabited P x))

theorem colouring (no : ∀ x, ¬ Walk P x x true) : Colours P (paint P) := by
  intro x y h eq
  have path (z : Node S) : Walk P z (base P z) (paint P z) :=
    Classical.choose_spec (show Related P z (base P z) from
      Classical.choose_spec (inhabited P z))
  have r := path x
  rw [same (.inl h), eq] at r
  have q := append r (back (path y))
  have zero : (paint P y ^^ paint P y) = false := by cases paint P y <;> rfl
  rw [zero] at q
  exact no y (.cons (.inr h) q)

theorem criterion (P : Spec S) : EP P ↔ ∀ x, ¬ Walk P x x true := by
  constructor
  · intro ep x p
    generalize e : true = b at p
    cases p with
    | nil => cases e
    | cons a _ =>
      rcases a with a | a
      · have k := (endpoints a).1
        exact k.2 (collapse ep k.1)
      · have k := (endpoints a).2
        exact k.2 (collapse ep k.1)
  · intro no
    exact coloured (colouring no)

theorem failure (bad : ¬ EP P) : ∃ x, Walk P x x true := by
  apply Classical.byContradiction
  intro no
  exact bad ((criterion P).mpr (fun x p => no ⟨x, p⟩))

end FrontierResearch.OddWalk
