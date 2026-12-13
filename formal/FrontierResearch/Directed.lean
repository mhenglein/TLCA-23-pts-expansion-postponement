import FrontierResearch.Interval

namespace FrontierResearch.Directed
open Alternating Interval
universe u
variable {α : Type u} {E : α → α → Prop} {a b c : α} {p : Bool}

/-- Forward walks. The bit is true exactly at odd length. -/
inductive Walk (E : α → α → Prop) : α → α → Bool → Prop where
  | nil {x : α} : Walk E x x false
  | snoc {x y z : α} {d : Bool} : Walk E x y d → E y z → Walk E x z (!d)

theorem Walk.push (h : E a b) (w : Walk E b c p) : Walk E a c (!p) := by
  induction w with
  | nil => exact .snoc .nil h
  | snoc _ k i => exact .snoc i k

/-- A walk with at least one step. -/
def Positive (E : α → α → Prop) (a c : α) (p : Bool) :=
  ∃ b, E a b ∧ Walk E b c (!p)

theorem Positive.walk (h : Positive E a c p) : Walk E a c p := by
  obtain ⟨_, i, j⟩ := h
  simpa using j.push i

theorem Walk.map {R : α → α → Prop} (le : ∀ {x y}, E x y → R x y)
    (w : Walk E a b p) : Walk R a b p := by
  induction w with
  | nil => exact .nil
  | snoc _ h i => exact .snoc i (le h)

theorem Positive.map {R : α → α → Prop} (le : ∀ {x y}, E x y → R x y)
    (w : Positive E a b p) : Positive R a b p := by
  obtain ⟨_, e, u⟩ := w
  exact ⟨_, le e, u.map le⟩

variable {S : Type u} {P : Spec S} {B : Bounds P} {x : Node S}

/-- In a tight interval no nonempty forward-closed part of the gap
    can be coloured with two colours that change on every arrow. -/
theorem narrow (t : Tight B) (red blue : Pool S)
    (rg : ∀ ⦃z⦄, red z → Gap B z) (bg : ∀ ⦃z⦄, blue z → Gap B z)
    (apart : ∀ ⦃z⦄, red z → ¬ blue z)
    (rb : ∀ ⦃y z⦄, red y → Edge B y z → blue z)
    (br : ∀ ⦃y z⦄, blue y → Edge B y z → red z) : ¬ red x := by
  let K : Pool S := fun z => B.lo z ∨ red z
  let J : Pool S := fun z => B.hi z ∧ ¬ blue z
  have l : Incl B.lo K := fun _ a => .inl a
  have h : Incl J B.hi := fun _ a => a.1
  have i : Incl K J := by
    rintro z (a | r)
    · exact ⟨B.sub a, fun b => (bg b).2 a⟩
    · exact ⟨(rg r).1, apart r⟩
  have pass : Incl K (F P J) := by
    rintro z (a | r)
    · exact anti P h (B.pass a)
    apply Classical.byContradiction
    intro no
    obtain ⟨_, j, _, e⟩ := critical (fun _ k => k) (l.trans i) h
      (t.exactly.2 (rg r).1) no
    exact j.2 (rb r e)
  have bound : Incl (F P K) J := by
    intro z g
    refine ⟨B.bound (anti P l g), ?_⟩
    intro b
    obtain ⟨_, _, n, e⟩ := critical l (i.trans h) (fun _ k => k) g
      (fun q => (bg b).2 (t.exactly.1 q))
    exact n (.inr (br b e))
  have m := (t ⟨K, J, i, pass, bound⟩ l h).1
  exact fun r => (rg r).2 (m (.inr r))

/-- The target depends on the starting triple. All steps point forward. -/
theorem pair (t : Tight B) (g : Gap B x) :
    ∃ y, Gap B y ∧ Walk (Edge B) x y false ∧ Walk (Edge B) x y true := by
  have stays {y d} (w : Walk (Edge B) x y d) : Gap B y := by
    cases w with
    | nil => exact g
    | snoc _ e => exact (ends e).2
  apply Classical.byContradiction
  intro no
  exact narrow t (fun y => Walk (Edge B) x y false) (fun y => Walk (Edge B) x y true)
    (fun _ h => stays h) (fun _ h => stays h)
    (fun _ r b => no ⟨_, stays r, r, b⟩)
    (fun _ _ w e => .snoc w e) (fun _ _ w e => .snoc w e) (.nil (x := x))

/-- Both walks can be nonempty and even start with the same edge. -/
theorem forward (t : Tight B) (g : Gap B x) :
    ∃ z y, Edge B x z ∧ Gap B y ∧ Walk (Edge B) z y true ∧ Walk (Edge B) z y false := by
  obtain ⟨z, _, _, e⟩ := critical (B := B) (fun _ k => k) B.sub (fun _ k => k)
    (t.exactly.2 g.1) (fun a => g.2 (t.exactly.1 a))
  obtain ⟨y, h, u, v⟩ := pair t (ends e).2
  exact ⟨z, y, e, h, v, u⟩

def Repeated (E : α → α → Prop) :=
  ∃ f : Nat → α, ∀ n, Positive E (f n) (f (n+1)) false ∧ Positive E (f n) (f (n+1)) true

theorem repeatGap (bad : ¬ EP P) (t : Tight B) : Repeated (Edge B) := by
  let V := {x : Node S // Gap B x}
  have step (x : V) : ∃ y : V, Positive (Edge B) x.val y.val false ∧
      Positive (Edge B) x.val y.val true := by
    obtain ⟨z, y, e, g, u, v⟩ := forward t x.property
    exact ⟨⟨y, g⟩, ⟨z, e, u⟩, ⟨z, e, v⟩⟩
  obtain ⟨x, g⟩ := nonempty bad B
  let f : Nat → V := Nat.rec ⟨x,g⟩ (fun _ v => Classical.choose (step v))
  exact ⟨fun n => (f n).val, fun n => Classical.choose_spec (step (f n))⟩

theorem failure (bad : ¬ EP P) : Repeated (Pivotal.Edge P) := by
  obtain ⟨B, t⟩ := tight P
  obtain ⟨f, h⟩ := repeatGap bad t
  exact ⟨f, fun n => ⟨(h n).1.map (original t), (h n).2.map (original t)⟩⟩

theorem criterion (P : Spec S) : EP P ↔ ¬ Repeated (Pivotal.Edge P) := by
  constructor
  · rintro ep ⟨_, h⟩
    obtain ⟨_, e, _⟩ := (h 0).1
    have k := (Pivotal.endpoints e).1
    exact k.2 (collapse ep k.1)
  · exact fun n => Classical.byContradiction (fun f => n (failure f))

end FrontierResearch.Directed
