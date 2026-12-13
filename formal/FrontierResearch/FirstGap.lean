import FrontierResearch.GapWalk

namespace FrontierResearch.FirstGap
open Tm Regular Spines Alternating Pivotal GapTerm GapWalk
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {ρ : Nat → Nat}
  {f a m T U A B X L b c : Tm S} {s : S}

abbrev Upper (P : Spec S) := usePool (high P)
abbrev Lower (P : Spec S) := usePool (low P)

theorem future (g : Upper P Γ m T) (w : Future P Γ Δ ρ) :
    Upper P Δ (m.ren ρ) (T.ren ρ) := by
  obtain ⟨_, h⟩ := g.2.1
  exact ⟨w.ordinary g.1, ⟨_, w.ordinary h⟩, g.2.2.move w⟩

theorem change (g : Upper P Γ m T) (h : D P Γ U (sort s)) (k : Conv T U) :
    Upper P Γ m U :=
  ⟨.conv rfl g.1 h k, ⟨_, h⟩, g.2.2.change k⟩

/-- Only the first slot is new. The later arguments all come from the
    lower class. No further renaming occurs in this particular test. -/
def Clash (P : Spec S) (Γ : List (Tm S)) (f a A B : Tm S) :=
  Valid P .only Γ ∧ Upper P Γ f (pi A B) ∧ Upper P Γ a A ∧
    ¬ Test P (Lower P) Γ (app f a) (B.inst a)

theorem edge (h : Clash P Γ f a A B) : Edge P ⟨Γ,f,pi A B⟩ ⟨Γ,a,A⟩ := by
  obtain ⟨v, u, j, k⟩ := h
  refine ⟨low P, fun _ a => a, included P, j, u, ?_⟩
  intro t
  apply k
  obtain ⟨_, dp⟩ := u.2.1
  intro args U path
  exact t.2.2.here v (.cons (.red .refl) dp j.1 (.inr rfl) (path.mono (fun g => .inl g)))

private theorem closed (h : ∀ Γ f a A B, ¬ Clash P Γ f a A B)
    (u : Upper P Γ f (pi A B)) (v : Upper P Γ a A) :
    Upper P Γ (app f a) (B.inst a) := by
  obtain ⟨_, g⟩ := u.2.1
  obtain ⟨_, d⟩ := codomain g
  refine ⟨.app u.1 v.1, ⟨_, instantiate d v.1⟩, ?_⟩
  intro Δ ρ w
  have k := future u w
  have l := future v w
  rw [ren_inst]
  exact Classical.byContradiction (fun n => h _ _ _ _ _ ⟨w.valid, k, l, n⟩)

/-- If there is no failure at the first slot, consume any upper list
    from the left. Only the empty lower test is needed at its end. -/
theorem first (ne : ¬ EP P) : ∃ Γ f a A B, Clash P Γ f a A B := by
  apply Classical.byContradiction
  intro fail
  have h : ∀ Γ f a A B, ¬ Clash P Γ f a A B :=
    fun _ _ _ _ _ z => fail ⟨_, _, _, _, _, z⟩
  apply ne
  apply (Alternating.criterion P).mpr
  intro x g
  apply close P
  refine ⟨g.1, g.2.1, ?_⟩
  intro Δ ρ w args U path
  have run {T m U : Tm S} {args : List (Tm S)} (u : Upper P Δ m T) (q : Spine P (Upper P) Δ T args U) :
      Root.Handles P Δ (feed m args) U := by
    induction q generalizing m with
    | nil c => exact changeH (u.2.2.here w.valid).empty c
    | cons c d _ v _ i => exact i (closed h (change u d c) v)
  intro V r
  exact run (future g w) path r

/-- An actual introduction, with an argument at the annotation itself.
    Even the term after the first contraction already has an R typing. -/
def Pair (P : Spec S) :=
  ∃ Γ L b B X c s, R P (L :: Γ) b B ∧ R P Γ (pi L B) (sort s) ∧ R P Γ (lam X c) L ∧
    Upper P Γ (lam L b) (pi L B) ∧ Upper P Γ (lam X c) L ∧
    ¬ Test P (Lower P) Γ (b.inst (lam X c)) (B.inst (lam X c))

theorem matched (h : Clash P Γ f a A B) : Pair P := by
  obtain ⟨x, y⟩ := endpoints (edge h)
  obtain ⟨v, u, k, n⟩ := h
  obtain ⟨_, _, rf⟩ := expose x
  obtain ⟨_, _, ra⟩ := expose y
  obtain ⟨_, _, p, aw, gd⟩ := (k.2.2.here v).empty ra
  obtain ⟨X, c, rfl, _, _⟩ := Root.fromLam p
  obtain ⟨L, b, E, C, t, l, w, z, bc, ec, body, prod, d⟩ :=
    Functions.matchBinder (u.2.2.here v).empty rf gd aw
  have r : Red f (lam L b) := rf.trans (.lam l z)
  have j : Red a (lam X c) := ra.trans p
  have al := aw.trans w
  have eq : Conv (pi A B) (pi L E) := .trans (.red (.pi al bc)) (.symm (.red (.pi .refl ec)))
  obtain ⟨_, dl⟩ := domain prod
  refine ⟨Γ, L, b, E, X, c, t, body, prod, d,
    change (down r u) (Subject.sound prod) eq,
    change (down j k) (Subject.sound dl) (.red al), ?_⟩
  intro q
  apply n
  have ty : Conv (B.inst a) (E.inst (lam X c)) :=
    .trans (.red (Root.arg B j)) (convSub (.trans (.red bc) (.symm (.red ec))) (single _))
  intro args T path
  exact expandH (q (path.change ty.symm)) (feedRed ((Red.app r j).trans .beta) args)

theorem occurs (k : R P (L :: Γ) b B) (p : R P Γ (pi L B) (sort s))
    (d : R P Γ (lam X c) L) (u : Upper P Γ (lam L b) (pi L B)) (v : Upper P Γ (lam X c) L)
    (n : ¬ Test P (Lower P) Γ (b.inst (lam X c)) (B.inst (lam X c))) :
    Actual P ⟨Γ,lam L b,pi L B⟩ ⟨Γ,lam X c,L⟩ ∧
    R P Γ (app (lam L b) (lam X c)) (B.inst (lam X c)) ∧
    R P Γ (b.inst (lam X c)) (B.inst (lam X c)) := by
  obtain ⟨_, _, q, g, i⟩ := Repair.generation d
  have h : Clash P Γ (lam L b) (lam X c) L B := by
    refine ⟨valid p, u, v, ?_⟩
    intro test
    apply n
    intro args T path
    exact stable (test path) (feedRed .beta args)
  exact ⟨⟨edge h, ⟨_, _, _, _, rfl, .red .refl, k, p⟩,
    ⟨_, _, _, _, rfl, .symm (.red q), g, i⟩⟩, .app (.abs k p) d, instantiate k d⟩

theorem criterion (P : Spec S) : EP P ↔ ¬ Pair P := by
  constructor
  · rintro ep ⟨_, _, _, _, _, _, _, k, p, d, u, v, n⟩
    have g := (endpoints (occurs k p d u v n).1.1).1
    exact g.2 (collapse ep g.1)
  · intro no
    apply Classical.byContradiction
    intro bad
    obtain ⟨_, _, _, _, _, h⟩ := first bad
    exact no (matched h)

end FrontierResearch.FirstGap
