import FrontierResearch.VisibleArgumentUse

namespace FrontierResearch.VisibleArgument
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open HeadCall (CanType Recover)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p s t : S}
  {U m n Y A C f g B X a b c : Tm S} {i j k l : Nat} {d : Tm S}

open SingleChange (Change SomeSort)
open DependentDomain (Fit)

theorem unavailable (h : Change P Γ A Y C) (r : Red Y (pi X B)) :
    ¬ Products P Γ i X B := by
  intro g
  obtain ⟨_, y⟩ := h.after
  obtain ⟨_, x⟩ := h.before
  obtain ⟨_, _, _, d, _⟩ := Pair.form x
  obtain ⟨_, q, t⟩ := move g (h.compatible.trans (.red r)) r y d
  rw [q.fromSort] at t
  exact h.no .refl _ t

/-- A reduct of the old function can already be reached, or it is
    not a lambda and has a common reduct preserving recoverability. -/
def Swap (P : Spec S) (Γ : List (Tm S)) (f g : Tm S) :=
  ∀ {m}, Red f m → Red g m ∨
    (NonLam m ∧ ∃ n, Red g n ∧ Red m n ∧ (CanType P Γ m → Recover P Γ n))

theorem Swap.app (u : Swap P Γ f g) (a : Tm S) : Swap P Γ (app f a) (app g a) := by
  intro m r
  obtain ⟨v, w, d, q, rfl | ⟨_, _, rfl, k⟩⟩ := Root.fromApp r
  · rcases u d with h | ⟨_, n, l, t, y⟩
    · exact .inl (.app h q)
    refine .inr ⟨(by intro _ _ e; cases e), Tm.app n w, .app l q, .app t .refl, ?_⟩
    rintro ⟨_, x⟩
    obtain ⟨_, _, p, b, _⟩ := Pair.appInv x
    exact HeadCall.suffix (Subject.reduction (Subject.sound p) t) (y ⟨_, p⟩) b
  · rcases u d with h | ⟨e, _⟩
    · exact .inl ((Red.app h q).trans (.trans .beta k))
    exact (e rfl).elim

theorem Swap.sort (u : Swap P Γ f g) (x : SomeSort P Γ f) : SomeSort P Γ g := by
  obtain ⟨_, _, r, y⟩ := x
  rcases u r with p | ⟨_, _, p, t, z⟩
  · exact ⟨_, _, p, y⟩
  obtain ⟨_, h, _, w⟩ := z ⟨_, y⟩
  obtain ⟨_, s⟩ := ProductHead.someSort w (Subject.reduction (Subject.sound y) (t.trans h))
  exact ⟨_, _, p.trans h, s⟩

def Accepts (P : Spec S) (Γ : List (Tm S)) (a A : Tm S) :=
  Fits P Γ a A ∨ Fit P Γ a A

theorem Accepts.replace (w : Accepts P Γ a A) (r : Red A X) (x : R P (X :: Γ) b B) :
    ∃ U, Red (B.inst a) U ∧ R P Γ (b.inst a) U := by
  rcases w with g | g
  · exact VisibleArgument.replace (g.project r) x
  obtain ⟨_, q, t⟩ := g.project r
  exact (DependentDomain.replace (DependentDomain.range _ _) q t x).finish

/-- A retained redex is R-typable. Its contractum has
    no R-typable reduct at any assignment. -/
def Obstruction (P : Spec S) (Γ : List (Tm S)) (a A b : Tm S) :=
  ∃ D c X B p, Red A D ∧ Red b c ∧ Red D X ∧ R P Γ a X ∧
    R P Γ (pi D B) (sort p) ∧ R P (D :: Γ) c B ∧
    ¬ Recover P Γ (c.inst a)

theorem contract (v : NF a) (h : ¬ Obstruction P Γ a A b) :
    Swap P Γ (app (lam A b) a) (b.inst a) := by
  intro m r
  obtain ⟨_, _, p, q, y⟩ := Root.fromApp r
  cases v.frozen q
  obtain ⟨_, c, rfl, k, l⟩ := Root.fromLam p
  rcases y with rfl | ⟨_, _, t, d⟩
  · refine .inr ⟨(by intro _ _ e; cases e), c.inst a, l.sub (single a), .beta, ?_⟩
    rintro ⟨_, x⟩
    obtain ⟨_, _, z, a', _⟩ := Pair.appInv x
    obtain ⟨_, _, j, y, w⟩ := Repair.generation z
    obtain ⟨_, _, e, g, _⟩ := j.pi_inv
    cases e
    exact Classical.byContradiction fun bad => h ⟨_, _, _, _, _, k, l, g, a', w, y, bad⟩
  · cases t
    exact .inl ((l.sub (single a)).trans d)

theorem Obstruction.miss (h : Obstruction P Γ a A b) : ¬ Accepts P Γ a A := by
  obtain ⟨_, _, _, _, _, k, _, _, _, _, y, bad⟩ := h
  intro w
  obtain ⟨_, _, x⟩ := w.replace k y
  exact bad ⟨_, .refl, _, x⟩

end FrontierResearch.VisibleArgument
