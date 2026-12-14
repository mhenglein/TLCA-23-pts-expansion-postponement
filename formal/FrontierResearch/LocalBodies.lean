import FrontierResearch.RequestSupportMin
import FrontierResearch.Companion

namespace FrontierResearch.LocalBodies
open Tm Regular Uniqueness FinitePlan RequestSupport
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m A B T U a b f C : Tm S} {k n lo i : Nat} {p q t : S}

/-- At a minimum there are no failure cones with a shorter old prefix. -/
def Least (P : Spec S) (lo n : Nat) :=
  ∀ i, i < n → ¬ Size (Miss P) lo i

/-- The ambient length, not the size of the syntax, changes under binders. -/
def AtPrefix (lo n k : Nat) (Γ : List (Tm S)) :=
  Γ.length = k + n ∧ lo < Γ.length

theorem AtPrefix.next (e : AtPrefix lo n k Γ) :
    AtPrefix lo n (k+1) (A :: Γ) := by
  unfold AtPrefix at *
  simp only [List.length_cons]
  omega

def Solves (P : Spec S) (Γ : List (Tm S)) (m : Tm S) :=
  ∀ ⦃T⦄, Valid P .only Γ → D P Γ m T → Repair.Infer P Γ m T

/-- At an actual binder, recover the requested sort on a reduct of the
    actual assignment. The domain and rule are required to produce Miss. -/
def Returns (P : Spec S) (Γ : List (Tm S)) (m : Tm S) :=
  ∀ ⦃Δ A p q t C⦄, Γ = A :: Δ → R P Δ A (sort p) → P.rule p q t →
    R P Γ m C → D P Γ C (sort q) → ∃ F, Red C F ∧ R P Γ F (sort q)

theorem call (l : Least P lo n) (e : AtPrefix lo n k Γ) (h : Call k m) :
    Returns P Γ m := by
  intro Δ A p q t C eq a r body d
  obtain ⟨_, plan, _⟩ := escape (meetsMiss P) body
  obtain ⟨lt, V, cv, o⟩ := result plan h
  apply Classical.byContradiction
  intro bad
  have cone : Cone (Miss P) ⟨Γ, V, q⟩ := by
    intro W vw
    have cw := cv.trans vw
    exact ⟨Subject.reduction d cw, ⟨Δ, A, p, t, m, eq, a, r, .reduce rfl body cw⟩,
      fun w => bad ⟨W, cw, w⟩⟩
  obtain ⟨len, big⟩ := e
  exact l (Γ.length - (k+1)) (by omega)
    ⟨⟨Γ, V, q⟩, k+1, cone, o, show Γ.length = _ by omega, big⟩

theorem literalBody (h : Form m) : Returns P Γ m := by
  intro Δ A p q t C _ _ _ body d
  obtain ⟨_, u, _⟩ := escape (meetsMiss P) body
  obtain ⟨_, rfl⟩ := literal u h
  exact ⟨_, .refl, Companion.sortAt (valid body) d (.red .refl)⟩

theorem adjust (i : Repair.Infer P Γ m T) (c : Conv T U) : Repair.Infer P Γ m U := by
  obtain ⟨_, r, h⟩ := i
  obtain ⟨_, u, v⟩ := (c.symm.trans (.red r)).join
  exact ⟨_, u, .reduce rfl h v⟩

theorem variableTerm : Solves P Γ (var i) := by
  intro T v d
  cases view d with
  | varAt l c => exact adjust ⟨_, .refl, v.vars l⟩ c

theorem sortTerm : Solves P Γ (sort p) := by
  intro T v d
  cases view d with
  | ax a c => exact adjust ⟨_, .refl, v.sorts a⟩ c

theorem productTerm (i : Solves P Γ A) (j : Solves P (A :: Γ) B) :
    Solves P Γ (pi A B) := by
  intro T v d
  cases view d with
  | prod a b r c =>
    have x := Repair.exactSort (i v a)
    exact adjust ⟨_, .refl, .prod x (Repair.exactSort (j (v.extend x) b)) r⟩ c

theorem appTerm (i : Solves P Γ f) (j : Solves P Γ a) : Solves P Γ (app f a) := by
  intro T v d
  cases view d with
  | app f' a' c =>
    obtain ⟨_, r, u⟩ := i v f'
    obtain ⟨_, _, rfl, dom, cod⟩ := r.pi_inv
    obtain ⟨_, arg, w⟩ := j v a'
    obtain ⟨_, l, g⟩ := Conv.join ((Conv.red dom).symm.trans (.red arg))
    exact adjust ⟨_, Red.sub cod (single a),
      .app (.reduce rfl u (.pi l .refl)) (.reduce rfl w g)⟩ c

theorem lamTerm (i : Solves P Γ A) (j : Solves P (A :: Γ) b)
    (s : Returns P (A :: Γ) b) : Solves P Γ (lam A b) := by
  intro T v d
  cases view d with
  | abs body form c =>
    cases view form with
    | prod a dB r _ =>
      have x := Repair.exactSort (i v a)
      obtain ⟨_, bc, u⟩ := j (v.extend x) body
      obtain ⟨_, cf, y⟩ := s rfl x r u (Subject.reduction dB bc)
      exact adjust ⟨_, .pi .refl (bc.trans cf),
        .abs (.reduce rfl u cf) (.prod x y r)⟩ c

/-- Extract the same kind of minimum for each syntax restriction. -/
theorem exclude (test : List (Tm S) → Nat → Tm S → Prop)
    (ok : ∀ {n k Γ m}, Least P lo n → AtPrefix lo n k Γ → test Γ k m → Solves P Γ m)
    (bad : ¬ EP P) :
    ∃ x k, Cone (Miss P) x ∧ lo < x.ctx.length ∧ k ≤ x.ctx.length ∧ Old k x.term ∧
      ∀ ⦃v⦄, Red x.term v → ¬ test x.ctx k v := by
  obtain ⟨w, g, big⟩ := unbounded (seeded bad) lo
  obtain ⟨n, ⟨y, k, cone, old, eq, hi⟩, l⟩ :=
    minimal (X := Miss P) (lo := lo) (n := w.ctx.length) ⟨w, 0, g, oldZero _, by omega, big⟩
  refine ⟨y, k, cone, hi, by omega, old, ?_⟩
  intro v r h
  obtain ⟨d, ⟨_, _, _, _, _, _, _, _, b'⟩, no⟩ := cone r
  exact no (Repair.exactSort (ok l ⟨eq, hi⟩ h (valid b') d))

end FrontierResearch.LocalBodies
