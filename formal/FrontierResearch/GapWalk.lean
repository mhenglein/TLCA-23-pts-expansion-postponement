import FrontierResearch.GapTerm
import FrontierResearch.Directed

namespace FrontierResearch.GapWalk
open Tm Root Regular Spines Alternating Pivotal Directed GapTerm
universe u
variable {S : Type u} {P : Spec S} {M : Pool S} {Γ : List (Tm S)}
  {m n T U a b : Tm S} {x y : Node S} {args : List (Tm S)} {p : Bool}

def put (x : Node S) (m : Tm S) : Node S := ⟨x.ctx,m,x.type⟩

/-- Retain a whole derivation of a list. Each use of the new argument
    gets the same reduct. Convert the start of the tail at that position. -/
theorem replace (r : Red y.term b)
    (s : Spine P (usePool (add M y)) Γ T args U) (f : Tm S) :
    ∃ xs, Spine P (usePool (add M (put y b))) Γ T xs U ∧
      Red (feed f args) (feed f xs) := by
  induction s generalizing f with
  | nil c => exact ⟨[], .nil c, .refl⟩
  | @cons _ z A E rest _ _ c d g h _ ih =>
    rcases h with k | e
    · obtain ⟨_, v, u⟩ := ih (app f z)
      exact ⟨_, .cons c d g (.inl k) v, u⟩
    · subst y
      obtain ⟨xs, v, u⟩ := ih (app f z)
      exact ⟨b :: xs, .cons c d (Subject.reduction g r) (.inr rfl)
        (v.change (.symm (.red (arg E r)))), u.trans (feedRed (.app .refl r) xs)⟩

/-- Both endpoints can move at once, keeping the same intermediate
    class M and the same final type demanded of the failing list. -/
theorem move (e : Edge P x y) (r : Red x.term a) (s : Red y.term b) :
    Edge P (put x a) (put y b) := by
  obtain ⟨M, l, h, hy, g, no⟩ := e
  refine ⟨M, l, h, down s hy, down r g, ?_⟩
  intro j
  apply no
  refine ⟨g.1, g.2.1, ?_⟩
  intro Δ ρ w xs T path
  obtain ⟨zs, k, q⟩ := replace s path (x.term.ren ρ)
  exact expandH (j.2.2 w k) (q.trans (feedRed (r.ren ρ) zs))

theorem target (e : Edge P x y) : Valid P .only y.ctx := by
  obtain ⟨_, _, _, _, _, _, _, _, w, _⟩ := witness e
  exact w.valid

def Actual (P : Spec S) (x y : Node S) :=
  Edge P x y ∧ Intro P x ∧ Intro P y

private theorem selectAll (P : Spec S) :
    ∃ f : Node S → Node S, ∀ x, Valid P .only x.ctx → Gap P x →
      ∃ a, f x = put x a ∧ Red x.term a ∧ Intro P (f x) := by
  have pick (x : Node S) : ∃ a, Valid P .only x.ctx → Gap P x →
      Red x.term a ∧ Intro P (put x a) := by
    by_cases h : Valid P .only x.ctx ∧ Gap P x
    · obtain ⟨a, r, k⟩ := realize h.2 h.1
      exact ⟨a, fun _ _ => ⟨r, k⟩⟩
    · exact ⟨x.term, fun v g => (h ⟨v,g⟩).elim⟩
  exact ⟨fun x => put x (Classical.choose (pick x)),
    fun x v g => ⟨_, rfl, Classical.choose_spec (pick x) v g⟩⟩

/-- The first vertex need not be in a valid context. After its first
    edge this is automatic, including at every intermediate vertex. -/
theorem realizeWalks (h : Repeated (Edge P)) : Repeated (Actual P) := by
  obtain ⟨f, hf⟩ := selectAll P
  have one {z t} (v : Valid P .only z.ctx) (e : Edge P z t) : Actual P (f z) (f t) := by
    obtain ⟨_, a, r, i⟩ := hf z v (endpoints e).1
    obtain ⟨_, b, s, j⟩ := hf t (target e) (endpoints e).2
    exact ⟨by rw [a,b]; exact move e r s, i, j⟩
  have many {z t d} (v : Valid P .only z.ctx) (w : Walk (Edge P) z t d) :
      Valid P .only t.ctx ∧ Walk (Actual P) (f z) (f t) d := by
    induction w with
    | nil => exact ⟨v, .nil⟩
    | snoc _ e i => exact ⟨target e, .snoc i.2 (one i.1 e)⟩
  have pos {z t d} (v : Valid P .only z.ctx) (w : Positive (Edge P) z t d) :
      Positive (Actual P) (f z) (f t) d := by
    obtain ⟨_, e, u⟩ := w
    exact ⟨_, one v e, (many (target e) u).2⟩
  obtain ⟨g, k⟩ := h
  refine ⟨fun i => f (g (i+1)), fun i => ?_⟩
  obtain ⟨_, e, w⟩ := (k i).1
  have v := (many (target e) w).1
  exact ⟨pos v (k (i+1)).1, pos v (k (i+1)).2⟩

theorem criterion (P : Spec S) : EP P ↔ ¬ Repeated (Actual P) := by
  constructor
  · rintro ep ⟨_, h⟩
    obtain ⟨_, e, _⟩ := (h 0).1
    have g := (endpoints e.1).1
    exact g.2 (collapse ep g.1)
  · exact fun n => (Directed.criterion P).mpr (fun h => n (realizeWalks h))

end FrontierResearch.GapWalk
