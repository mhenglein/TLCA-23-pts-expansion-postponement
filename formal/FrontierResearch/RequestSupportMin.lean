import FrontierResearch.RequestSupport

namespace FrontierResearch.RequestSupport
open Tm Regular FinitePlan
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {m A B T U a : Tm S} {k n i : Nat} {L : List (Node S)} {X : Node S → Prop} {x : Node S}

/-- A sort or product subject has only sorts as plan outputs. -/
def Form : Tm S → Prop
  | sort _ | pi _ _ => True
  | _ => False

theorem literal (p : Plan P Γ m T L) (f : Form m) : ∃ s, T = sort s := by
  induction p with
  | ax | prod => exact ⟨_, rfl⟩
  | reduce _ r i =>
    obtain ⟨_, rfl⟩ := i f
    exact ⟨_, r.fromSort⟩
  | _ => cases f

/-- At each lambda inspect its immediate body, then check both children.
    k counts the younger declarations, including intervening binders. -/
def Simple (k : Nat) : Tm S → Prop
  | var _ | sort _ => True
  | app f b => Simple k f ∧ Simple k b
  | pi A b => Simple k A ∧ Simple (k+1) b
  | lam A b => (Call (k+1) b ∨ Form b) ∧ Simple k A ∧ Simple (k+1) b

def Below (n : Nat) (x : Node S) :=
  ∃ j, Drops j x.term ∧ j ≤ x.ctx.length ∧ x.ctx.length < j + n

theorem entry (p : Plan P Γ m T L) (e : Γ.length = k + n)
    (h : Simple k m) (a : x ∈ L) : Below n x ∨ ∃ s, x.term = sort s := by
  induction p generalizing k with
  | ax | get => cases a
  | app _ _ i j =>
    rcases List.mem_append.mp a with z | z
    · exact i e h.1 z
    · exact j e h.2 z
  | prod _ _ _ i j =>
    rcases List.mem_append.mp a with z | z
    · exact i e h.1 z
    · exact j (k := k+1) (by simp only [List.length_cons]; omega) h.2 z
  | abs _ b _ _ i j =>
    rcases List.mem_cons.mp a with rfl | z
    · rcases h.1 with c | f
      · obtain ⟨lt, d⟩ := result b c
        exact .inl ⟨_, d, lt, by simp only [List.length_cons]; omega⟩
      · exact .inr (literal b f)
    rcases List.mem_append.mp z with g | g
    · exact i e h.2.1 g
    · exact j (k := k+1) (by simp only [List.length_cons]; omega) h.2.2 g
  | reduce _ _ i => exact i e h a

def Size (X : Node S → Prop) (lo n : Nat) :=
  ∃ x k, Cone X x ∧ Old k x.term ∧ x.ctx.length = k + n ∧ lo < x.ctx.length

variable {lo : Nat}

theorem descend (t : Trap P X) (d : Cone X x) (hi : lo < x.ctx.length)
    (e : x.ctx.length = k + n)
    (h : Simple k x.term) : ∃ r, r < n ∧ Size X lo r := by
  obtain ⟨_, p, _, y, a, g⟩ := nonvacuous t (d .refl)
  rcases entry p e h a with ⟨j, ⟨v, rv, o⟩, l, s⟩ | ⟨q, eq⟩
  · have c : Cone X ⟨y.ctx, v, y.level⟩ := fun _ r => g (rv.trans r)
    refine ⟨y.ctx.length - j, ?_, ⟨y.ctx, v, y.level⟩, j, c, o, ?_, Nat.lt_trans hi (deeper (x := y) p a)⟩
    · omega
    · change y.ctx.length = _
      omega
  · have z := hasLambda t (g .refl)
    rw [eq] at z
    exact False.elim (Nat.lt_irrefl 0 z)

theorem minimal (a : Size X lo n) :
    ∃ r, Size X lo r ∧ ∀ i, i < r → ¬ Size X lo i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ i, i < n ∧ Size X lo i
    · obtain ⟨_, l, b⟩ := h
      exact ih _ l b
    · exact ⟨n, a, fun i l b => h ⟨i, l, b⟩⟩

/-- A whole cone of minimum support must always escape the syntax test.
    Even the arguments may individually discard arbitrary dependencies. -/
theorem obstruction (t : Trap P X) (lo : Nat) :
    ∃ x k, Cone X x ∧ lo < x.ctx.length ∧ k ≤ x.ctx.length ∧ Old k x.term ∧
      ∀ ⦃v⦄, Red x.term v → ¬ Simple k v := by
  obtain ⟨w, g, big⟩ := unbounded t lo
  obtain ⟨n, ⟨y, k, c, o, eq, hi⟩, least⟩ :=
    minimal (X := X) (lo := lo) (n := w.ctx.length) ⟨w, 0, g, oldZero _, by omega, big⟩
  refine ⟨y, k, c, hi, by omega, o, ?_⟩
  intro v r h
  have z : Cone X ⟨y.ctx, v, y.level⟩ := fun _ d => c (r.trans d)
  obtain ⟨_, l, f⟩ := descend t z hi eq h
  exact least _ l f

theorem necessary (bad : ¬ EP P) (lo : Nat) :
    ∃ x k, Cone (Miss P) x ∧ lo < x.ctx.length ∧ k ≤ x.ctx.length ∧ Old k x.term ∧
      ∀ ⦃v⦄, Red x.term v → ¬ Simple k v :=
  obstruction (seeded bad) lo

end FrontierResearch.RequestSupport
