import FrontierResearch.LambdaInputCriterion
import FrontierResearch.NormalDomain

namespace FrontierResearch.CofinalSort
open Tm Regular LambdaInput NormalDomain BareResult
open ExtraArgument.Fixed (NF)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m n X Y A B N V T C : Tm S} {a b c d p q s : S}

/-- The test looks only at products with a lambda-free domain and an
    unused binder. The R type of the later product is unrestricted. -/
def Test (P : Spec S) :=
  ∀ ⦃Γ N B s⦄, Bare N → R P Γ (pi N (B.ren Nat.succ)) (sort s) →
    ∀ ⦃C⦄, Red B C →
    ∃ Y T, Red (pi N (C.ren Nat.succ)) Y ∧ R P Γ Y T

/-- The new domain represents sort choices only. The old variable
    remains available to the body, even for dependent products. -/
theorem repair (h : Test P) : Repair.Cofinal P := by
  intro Γ A B C s w r
  obtain ⟨a, b, da, db, rule⟩ := Pair.form w
  obtain ⟨Ξ, ρ, N, extra, bare, dn, pull⟩ := representative da (valid db)
  have t := Has.prod dn (.wk (extra.push db) dn) rule
  obtain ⟨Y, T, k, u⟩ := h bare t (r.ren ρ)
  obtain ⟨_, _, rfl, l, i⟩ := k.pi_inv
  cases bare.fixed l
  obtain ⟨_, v⟩ := ProductHead.someSort u
    (Subject.reduction (Subject.sound t) ((Red.pi .refl ((r.ren ρ).ren _)).trans k))
  obtain ⟨_, _, x, y, z⟩ := Pair.form v
  have f := i.ren Nat.pred
  rw [Thin.lower] at f
  obtain ⟨_, j, e⟩ := extra.pull (valid db) f (Thin.drop (valid dn) y i)
  exact ⟨_, _, j, .prod (pull x) e z⟩

/-- No prescribed sort and no bound on the delay to a sorted reduct. -/
def Persistent (P : Spec S) :=
  ∀ ⦃Γ m p⦄, R P Γ m (sort p) → Cofinal P Γ m

theorem test (h : Persistent P) : Test P := by
  intro Γ N B s _ w C r
  obtain ⟨_, _, d, v⟩ := h w (.pi .refl (r.ren _))
  exact ⟨_, _, d, v⟩

theorem persist (ep : EP P) : Persistent P := by
  intro Γ m p w v r
  exact ⟨_, p, .refl, Repair.exactSort
    (Repair.drop (ep _ _ _ (Subject.reduction (Subject.sound w) r)))⟩

theorem testIff (P : Spec S) : EP P ↔ Test P :=
  ⟨fun ep => test (persist ep), fun h => Repair.sufficient (repair h)⟩

theorem persistentIff (P : Spec S) : EP P ↔ Persistent P :=
  ⟨persist, fun h => (testIff P).mpr (test h)⟩

def arrow (N B : Tm S) := pi N (B.ren Nat.succ)

def Sorted (P : Spec S) (Γ : List (Tm S)) (N B : Tm S) :=
  ∃ s, R P Γ (arrow N B) (sort s)

def Reaches (P : Spec S) (Γ : List (Tm S)) (N B : Tm S) :=
  ∃ Y, Red B Y ∧ Sorted P Γ N Y

def Lost (P : Spec S) (Γ : List (Tm S)) (m : Tm S) :=
  ∀ ⦃v⦄, Red m v → ∀ T, ¬ R P Γ v T

theorem pullRed {ρ : Nat → Nat} (r : Red (B.ren ρ) Y) :
    ∃ V, Red B V ∧ Y = V.ren ρ := by
  apply r.preserve (Q := fun t => ∃ V, Red B V ∧ t = V.ren ρ) _ ⟨_, .refl, rfl⟩
  rintro _ _ ⟨_, h, rfl⟩ z
  obtain ⟨_, p, rfl⟩ := Subject.pull _ _ z
  exact ⟨_, h.trans p.red, rfl⟩

theorem recover (n' : Bare N) (r : Red (arrow N B) Y) (v : R P Γ Y T) :
    Reaches P Γ N B := by
  obtain ⟨_, _, rfl, h, i⟩ := r.pi_inv
  cases n'.fixed h
  obtain ⟨_, j, rfl⟩ := pullRed i
  exact ⟨_, j, ProductHead.input v .refl⟩

theorem lostIff (n' : Bare N) : Lost P Γ (arrow N B) ↔ ¬ Reaches P Γ N B := by
  constructor
  · rintro h ⟨_, r, _, g⟩
    exact h (.pi .refl (r.ren _)) _ g
  · exact fun h _ r _ v => h (recover n' r v)

/-- One total development of B. The result may reduce further by any path. -/
def Round (P : Spec S) :=
  ∀ ⦃Γ N B⦄, Bare N → Sorted P Γ N B → Reaches P Γ N (dev B)

theorem Reaches.before (r : Red B C) (h : Reaches P Γ N C) : Reaches P Γ N B := by
  obtain ⟨_, k, z⟩ := h
  exact ⟨_, r.trans k, z⟩

theorem Round.follow (h : Round P) (z : Bare N) (e : Sorted P Γ N B) {k : Nat}
    (p : Parallel.Rounds k B C) : Reaches P Γ N C := by
  induction k generalizing B C with
  | zero => cases p; exact ⟨_, .refl, e⟩
  | succ _ ih =>
    cases p with
    | next a b =>
      obtain ⟨_, r, g⟩ := h z e
      obtain ⟨_, l, f⟩ := Parallel.project (a.triangle.red.trans r) b
      exact Reaches.before f (ih g l)

theorem roundIff (P : Spec S) : EP P ↔ Round P := by
  constructor
  · rintro ep Γ N B z ⟨s, g⟩
    obtain ⟨_, _, l, u⟩ := (testIff P).mp ep z g (Par.id B).triangle.red
    exact recover z l u
  · intro h
    apply (testIff P).mpr
    intro Γ N B s z w C r
    obtain ⟨_, p⟩ := Parallel.count r
    obtain ⟨_, f, _, u⟩ := h.follow z ⟨_, w⟩ p
    exact ⟨_, _, .pi .refl (f.ren _), u⟩

/-- The later assignment may have any type, in the same system. -/
theorem failure (P : Spec S) : ¬ EP P ↔
    ∃ Γ N B p, Bare N ∧ R P Γ (arrow N B) (sort p) ∧ Lost P Γ (arrow N (dev B)) := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    apply bad
    apply (roundIff P).mpr
    rintro Γ N B n' ⟨p, w⟩
    exact Classical.byContradiction fun h => no ⟨Γ, N, B, p, n', w, (lostIff n').mpr h⟩
  · rintro ⟨_, _, _, _, n', w, h⟩ ep
    exact (lostIff n').mp h ((roundIff P).mp ep n' ⟨_, w⟩)

theorem Lost.red (g : Lost P Γ m) (r : Red m n) : Lost P Γ n :=
  fun _ u => g (r.trans u)

theorem Lost.weaken (g : Lost P Γ m) (w : R P Γ X (sort p)) :
    Lost P (X :: Γ) (m.ren Nat.succ) := by
  intro v r T d
  have z := r.ren Nat.pred
  rw [Thin.lower] at z
  exact g z _ (Thin.drop (valid w) d r)

theorem Lost.exclude (w : R P Γ m (sort p)) (r : Red m n) (g : Lost P Γ n) : ¬ EP P := by
  intro ep
  obtain ⟨_, _, f, t⟩ := persist ep w r
  exact g f _ t

open FailedReturn (NoNormal)

/-- The source supplies its own fresh inhabitant, at every requested depth. -/
theorem gone (w : R P Γ m (sort p)) (r : Red m n) (g : Lost P Γ n)
    (nn : NoNormal n) (lo : Nat) : Gone P lo := by
  have u : NoNormal (n.ren Nat.succ) := by
    intro V k nf
    have e := k.ren Nat.pred
    rw [Thin.lower] at e
    exact nn e (nf.ren Nat.pred)
  induction lo with
  | zero =>
    exact ⟨m :: Γ, _, n.ren Nat.succ, var 0, p, Nat.succ_pos Γ.length, .wk w w, r.ren _,
      .reduce rfl (.start w) (r.ren _), u, fun _ h s => g.weaken w h (sort s)⟩
  | succ lo ih =>
    obtain ⟨Δ, W, C, b, q, hi, a', k, y, d, miss⟩ := ih
    refine ⟨W :: Δ, _, C.ren Nat.succ, _, q, Nat.succ_lt_succ hi, .wk a' a', k.ren _,
      .wk y a', ?_, ?_⟩
    · intro V z nf
      have e := z.ren Nat.pred
      rw [Thin.lower] at e
      exact d e (nf.ren Nat.pred)
    · intro V z s x
      have e := z.ren Nat.pred
      rw [Thin.lower] at e
      exact miss e s (Thin.drop (valid a') x z)

theorem arrowNormal (z : Bare N) (f : NF B) : NF (arrow N B) := by
  apply NF.pi _ (f.ren Nat.succ)
  clear f
  induction z with
  | var => exact .var
  | sort => exact .sort
  | prod _ _ i j => exact .pi i j
  | app g _ i j =>
    apply NF.app i j
    rintro _ _ eq
    cases eq
    cases g

theorem arrowDivergent (nn : NoNormal B) (N : Tm S) : NoNormal (arrow N B) := by
  intro V r nf
  obtain ⟨_, _, rfl, _, i⟩ := r.pi_inv
  cases nf with
  | pi _ f =>
    have k := i.ren Nat.pred
    rw [Thin.lower] at k
    exact nn k (f.ren Nat.pred)

theorem devArrow (z : Bare N) (B : Tm S) : dev (arrow N B) = arrow N (dev B) := by
  simp only [arrow, dev, z.fixed (Par.id N).triangle.red, Development.renames]

end FrontierResearch.CofinalSort
