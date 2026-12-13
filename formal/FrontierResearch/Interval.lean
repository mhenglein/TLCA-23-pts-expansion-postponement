import FrontierResearch.Maximal
import FrontierResearch.Pivotal

namespace FrontierResearch.Interval
open Alternating
universe u
variable {S : Type u} {P : Spec S} {x y : Node S} {K J : Pool S}

/-- A lower class passes even the largest test. Every triple outside
    the upper class fails even the smallest one. -/
structure Bounds (P : Spec S) where
  lo : Pool S
  hi : Pool S
  sub : Incl lo hi
  pass : Incl lo (F P hi)
  bound : Incl (F P lo) hi

def Tight (B : Bounds P) :=
  ∀ C : Bounds P, Incl B.lo C.lo → Incl C.hi B.hi → Incl C.lo B.lo ∧ Incl B.hi C.hi

private abbrev Votes (S : Type u) := Maximal.SetOf (Node S × Bool)
private def yes (V : Votes S) : Pool S := fun x => V (x, true)
private def may (V : Votes S) : Pool S := fun x => ¬ V (x, false)

private def Admits (P : Spec S) (V : Votes S) :=
  Incl (yes V) (may V) ∧ Incl (yes V) (F P (may V)) ∧ Incl (F P (yes V)) (may V)

/-- Only consistency between a positive and a negative decision requires
    a chain. The two test bounds follow from antitonicity. -/
private theorem chain (C : Votes S → Prop) (lin : Maximal.Chain C)
    (v : ∀ V, C V → Admits P V) : Admits P (Maximal.join C) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨A, a, p⟩ ⟨B, b, q⟩
    rcases lin a b with l | l
    · exact (v B b).1 (x := x) (l p) q
    · exact (v A a).1 (x := x) p (l q)
  · rintro x ⟨A, a, p⟩
    exact anti P (K := may (Maximal.join C)) (J := may A) (fun _ h z => h ⟨A, a, z⟩) ((v A a).2.1 (x := x) p)
  · rintro x g ⟨A, a, q⟩
    exact (v A a).2.2 (x := x) (anti P (fun _ h => ⟨A, a, h⟩) g) q

theorem tight (P : Spec S) : ∃ B : Bounds P, Tight B := by
  obtain ⟨V, ⟨s, t, u⟩, max⟩ := Maximal.existsMax (chain (P := P))
  refine ⟨⟨yes V, may V, s, t, u⟩, ?_⟩
  intro B l r
  let W : Votes S := fun (x, b) => if b then B.lo x else ¬ B.hi x
  have e : may W = B.hi := by
    funext x
    exact propext (Classical.not_not)
  have a : Admits P W := by
    unfold Admits
    rw [e]
    exact ⟨B.sub, B.pass, B.bound⟩
  have m : Maximal.Sub W V := by
    apply max W a
    rintro ⟨x, b⟩ h
    cases b
    · exact fun j => r (x := x) j h
    · exact l (x := x) h
  exact ⟨fun x h => m (x := (x, true)) h,
    fun x h => Classical.byContradiction (fun n => h (m (x := (x, false)) n))⟩

variable {B : Bounds P}

theorem Tight.exactly (t : Tight B) : Incl (F P B.hi) B.lo ∧ Incl B.hi (F P B.lo) :=
  t ⟨_, _, anti P B.sub, anti P B.bound, anti P B.pass⟩ B.pass B.bound

def Gap (B : Bounds P) (x : Node S) := B.hi x ∧ ¬ B.lo x

theorem nonempty (bad : ¬ EP P) (B : Bounds P) : ∃ x, Gap B x := by
  apply Classical.byContradiction
  intro n
  have i : Incl B.hi B.lo := by
    intro x h
    exact Classical.byContradiction (fun k => n ⟨x, h, k⟩)
  exact bad (fixed (K := B.lo) (B.pass.trans (anti P B.sub)) (B.bound.trans i))

/-- Only additions between the chosen bounds count. -/
def Edge (B : Bounds P) (x y : Node S) :=
  ∃ M, Incl B.lo M ∧ Incl M B.hi ∧ B.hi y ∧ F P M x ∧ ¬ F P (Pivotal.add M y) x

theorem ends (e : Edge B x y) : Gap B x ∧ Gap B y := by
  obtain ⟨M, l, h, v, g, no⟩ := e
  have i : Incl (Pivotal.add M y) B.hi := by
    rintro z (a | rfl)
    · exact h a
    · exact v
  refine ⟨⟨B.bound (anti P l g), fun k => no (anti P i (B.pass k))⟩, v, ?_⟩
  intro b
  apply no
  apply anti P _ g
  rintro z (a | rfl)
  · exact a
  · exact l b

theorem original (t : Tight B) (e : Edge B x y) : Pivotal.Edge P x y := by
  have lo : Incl (low P) B.lo := fun _ h =>
    h B.lo ((anti P t.exactly.2).trans t.exactly.1)
  have hi : Incl B.hi (high P) := t.exactly.2.trans (anti P lo)
  obtain ⟨M, l, u, v, g, n⟩ := e
  exact ⟨M, lo.trans l, u.trans hi, hi v, g, n⟩

theorem critical (l : Incl B.lo K) (i : Incl K J) (h : Incl J B.hi)
    (g : F P K x) (no : ¬ F P J x) : ∃ y, J y ∧ ¬ K y ∧ Edge B x y := by
  apply Classical.byContradiction
  intro missing
  apply no
  refine ⟨g.1, g.2.1, ?_⟩
  intro Δ ρ w args U path
  have step : ∀ M, Incl K M → Incl M J → F P M x →
      ∀ y, J y → F P (Pivotal.add M y) x := by
    intro M a b d y r
    apply Classical.byContradiction
    intro fail
    refine missing ⟨y, r, ?_, M, l.trans a, b.trans h, h r, d, fail⟩
    intro k
    apply fail
    apply anti P _ d
    rintro z (p | rfl)
    · exact p
    · exact a k
  obtain ⟨_, _, _, t, j⟩ := Pivotal.finite path i (fun M => F P M x) g step
  intro v r
  exact t.2.2 w j r

end FrontierResearch.Interval
