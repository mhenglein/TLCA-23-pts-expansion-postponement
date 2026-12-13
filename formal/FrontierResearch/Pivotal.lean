import FrontierResearch.Alternating

namespace FrontierResearch.Pivotal
open Alternating Spines
universe u
variable {S : Type u} {P : Spec S} {K J : Pool S} {x y : Node S}

def add (K : Pool S) (y : Node S) : Pool S := fun z => K z ∨ z = y

/-- Adding only y changes a verdict at x. Both classes are between
    the two bounds. Nothing is required of tests outside this interval. -/
def Edge (P : Spec S) (x y : Node S) :=
  ∃ M : Pool S, Incl (low P) M ∧ Incl M (high P) ∧ high P y ∧
    F P M x ∧ ¬ F P (add M y) x

def Gap (P : Spec S) (x : Node S) := high P x ∧ ¬ low P x

theorem endpoints (e : Edge P x y) : Gap P x ∧ Gap P y := by
  obtain ⟨M, l, h, v, g, no⟩ := e
  have i : Incl (add M y) (high P) := by
    rintro z (a | rfl)
    · exact h a
    · exact v
  refine ⟨⟨anti P l g, fun k => no (anti P i (openLow P k))⟩, v, ?_⟩
  intro b
  apply no
  apply anti P _ g
  rintro z (a | rfl)
  · exact a
  · exact l b

/-- The actual failure has a finite list mentioning y. No choice of
    intermediate product types admits this same list using just M. -/
theorem witness (e : Edge P x y) :
    ∃ (M : Pool S) (ρ : Nat → Nat) (args : List (Tm S)) (U V : Tm S),
      Incl (low P) M ∧ Incl M (high P) ∧ F P M x ∧ Future P x.ctx y.ctx ρ ∧
      y.term ∈ args ∧ Spine P (usePool (add M y)) y.ctx (x.type.ren ρ) args U ∧
      ¬ Spine P (usePool M) y.ctx (x.type.ren ρ) args U ∧
      Red (feed (x.term.ren ρ) args) V ∧
      ¬ ∃ W T, Red V W ∧ Red U T ∧ R P y.ctx W T := by
  obtain ⟨M, l, h, _, g, no⟩ := e
  apply Classical.byContradiction
  intro missing
  apply no
  refine ⟨g.1, g.2.1, ?_⟩
  intro Δ ρ w args U path V p
  apply Classical.byContradiction
  intro bad
  have n : ¬ Spine P (usePool M) Δ (x.type.ren ρ) args U :=
    fun s => bad (g.2.2 w s p)
  obtain ⟨eq, k⟩ := needed path n
  subst Δ
  exact missing ⟨M, ρ, args, U, V, l, h, g, w, k, path, n, p, bad⟩
where
  needed {M : Pool S} {Δ T args U} (q : Spine P (usePool (add M y)) Δ T args U)
      (n : ¬ Spine P (usePool M) Δ T args U) : Δ = y.ctx ∧ y.term ∈ args := by
    induction q with
    | nil r => exact (n (.nil r)).elim
    | cons c d a h _ ih =>
      rcases h with k | eq
      · obtain ⟨u, v⟩ := ih (fun b => n (.cons c d a k b))
        exact ⟨u, .tail _ v⟩
      · subst y
        exact ⟨rfl, .head _⟩

/-- A finite list over J can be admitted one argument at a time.
    Retain any invariant preserved by such additions. -/
theorem finite {Γ T args U} (s : Spine P (usePool J) Γ T args U)
    (i : Incl K J) (Q : Pool S → Prop) (base : Q K)
    (step : ∀ M, Incl K M → Incl M J → Q M → ∀ y, J y → Q (add M y)) :
    ∃ M, Incl K M ∧ Incl M J ∧ Q M ∧ Spine P (usePool M) Γ T args U := by
  induction s with
  | nil c => exact ⟨K, fun _ k => k, i, base, .nil c⟩
  | @cons _ a A _ _ _ _ c d t j _ ih =>
    obtain ⟨M, l, h, q, path⟩ := ih
    let y : Node S := ⟨Γ, a, A⟩
    refine ⟨add M y, fun _ k => .inl (l k), ?_, step M l h q y j,
      .cons c d t (.inr rfl) (path.mono (fun k => .inl k))⟩
    rintro z (a | rfl)
    · exact h a
    · exact j

/-- Every change of verdict already occurs at a single addition.
    The two starting classes may both be infinite. -/
theorem critical (l : Incl (low P) K) (i : Incl K J) (h : Incl J (high P))
    (g : F P K x) (no : ¬ F P J x) : ∃ y, J y ∧ ¬ K y ∧ Edge P x y := by
  apply Classical.byContradiction
  intro missing
  apply no
  refine ⟨g.1, g.2.1, ?_⟩
  intro Δ ρ w args U path
  have step : ∀ M, Incl K M → Incl M J → F P M x → ∀ y, J y → F P (add M y) x := by
    intro M a b d y r
    apply Classical.byContradiction
    intro fail
    have edge : Edge P x y := ⟨M, l.trans a, b.trans h, h r, d, fail⟩
    apply missing
    refine ⟨y, r, ?_, edge⟩
    intro k
    apply fail
    apply anti P _ d
    rintro z (p | rfl)
    · exact p
    · exact a k
  obtain ⟨_, _, _, t, j⟩ := finite path i (fun M => F P M x) g step
  intro v r
  exact t.2.2 w j r

theorem next (k : Gap P x) : ∃ y, Gap P y ∧ Edge P x y := by
  obtain ⟨y, h, n, e⟩ := critical (fun _ i => i) (included P) (fun _ i => i)
    k.1 (fun q => k.2 (close P q))
  exact ⟨y, ⟨h, n⟩, e⟩

def Colours (P : Spec S) (c : Node S → Bool) :=
  ∀ ⦃x y⦄, Edge P x y → c x ≠ c y

/-- Keep low at false and high at true. -/
def mix (P : Spec S) (c : Node S → Bool) : Pool S := fun x =>
  low P x ∨ high P x ∧ c x = true

theorem coloured {c : Node S → Bool} (split : Colours P c) : EP P := by
  have l : Incl (low P) (mix P c) := fun _ k => .inl k
  have h : Incl (mix P c) (high P) := fun _ k => k.elim (fun b => included P b) (·.1)
  apply fixed (K := mix P c)
  · rintro x (k | ⟨k, pos⟩)
    · exact anti P h (openLow P k)
    apply Classical.byContradiction
    intro no
    obtain ⟨y, t, b, e⟩ := critical (fun _ i => i) l h k no
    exact split e (pos.trans (t.resolve_left b).2.symm)
  · intro x g
    apply Classical.byContradiction
    intro no
    obtain ⟨y, t, b, e⟩ := critical l h (fun _ i => i) g (fun i => no (.inl (close P i)))
    have a : c x ≠ true := fun p => no (.inr ⟨anti P l g, p⟩)
    have d : c y ≠ true := fun p => b (.inr ⟨t, p⟩)
    exact split e ((Bool.eq_false_iff.mpr a).trans (Bool.eq_false_iff.mpr d).symm)

theorem criterion (P : Spec S) : EP P ↔ ∃ c, Colours P c := by
  constructor
  · intro ep
    refine ⟨fun _ => false, ?_⟩
    intro x y e
    have k := (endpoints e).1
    exact (k.2 (collapse ep k.1)).elim
  · rintro ⟨_, c⟩
    exact coloured c

end FrontierResearch.Pivotal
