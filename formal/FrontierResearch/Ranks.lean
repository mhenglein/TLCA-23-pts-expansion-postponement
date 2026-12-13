import FrontierResearch.Spines

namespace FrontierResearch.Ranks
open Tm Regular Spines
universe u
variable {S : Type u} {P : Spec S} {r : S → Nat} {Γ Δ : List (Tm S)}
  {m a A B T U : Tm S} {n k : Nat} {ρ : Nat → Nat}

/-- The next argument has smaller rank. Later arguments cannot escape
    the original bound. Axioms and uniqueness play no role. -/
def Ordered (P : Spec S) (r : S → Nat) : Prop :=
  ∀ {s t u}, P.rule s t u → r s < r u ∧ r t ≤ r u

/-- Ask for one sorted representative. Other sorts may have higher rank. -/
def Cover (P : Spec S) (r : S → Nat) (Γ : List (Tm S)) (T : Tm S) (n : Nat) :=
  ∃ X u, Conv T X ∧ D P Γ X (sort u) ∧ r u ≤ n

def stage (P : Spec S) (r : S → Nat) : Nat → Spines.Class S
  | 0 => fun _ _ _ => False
  | k+1 => fun Γ m T => stage P r k Γ m T ∨
      Cover P r Γ T k ∧ Safe P (stage P r k) Γ m T

def pool (P : Spec S) (r : S → Nat) : Spines.Class S :=
  fun Γ m T => ∃ k, stage P r k Γ m T

theorem grow (le : k ≤ n) (h : stage P r k Γ m T) : stage P r n Γ m T := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private theorem entered (h : stage P r k Γ m T) :
    ∃ j, Cover P r Γ T j ∧ Safe P (stage P r j) Γ m T := by
  induction k with
  | zero => cases h
  | succ k ih =>
    rcases h with p | p
    · exact ih p
    · exact ⟨k, p⟩

/-- If two rankings are available, use the cheaper one. At the smaller
    stage the set of allowed spines is smaller as well. -/
theorem lower (h : pool P r Γ m T) (c : Cover P r Γ T n) : stage P r (n+1) Γ m T := by
  obtain ⟨_, hk⟩ := h
  obtain ⟨i, d, g⟩ := entered hk
  rcases Nat.le_total i n with p | p
  · exact grow (Nat.succ_le_succ p) (Or.inr ⟨d, g⟩)
  refine Or.inr ⟨c, ?_⟩
  intro Δ ρ w args U xs u q
  exact g w (xs.mono (fun z => grow p z)) q

private theorem generation (h : D P Γ (pi A B) T) :
    ∃ s t u, D P Γ A (sort s) ∧ D P (A :: Γ) B (sort t) ∧ P.rule s t u ∧ Conv (sort u) T := by
  generalize e : pi A B = m at h
  induction h generalizing A B with
  | prod a b p =>
    cases e
    exact ⟨_, _, _, a, b, p, .red .refl⟩
  | @wk _ m _ _ _ _ hx ih _ =>
    cases m with
    | pi =>
      change pi _ _ = pi _ _ at e
      cases e
      obtain ⟨_, _, _, a, b, p, c⟩ := ih rfl
      exact ⟨_, _, _, .wk a hx, below b hx, p, convRen c Nat.succ⟩
    | _ => cases e
  | conv _ _ _ c ih _ =>
    obtain ⟨_, _, _, a, b, p, q⟩ := ih e
    exact ⟨_, _, _, a, b, p, q.trans c⟩
  | reduce bad => cases bad
  | _ => cases e

theorem step (order : Ordered P r) (h : Cover P r Γ T n)
    (c : Conv T (pi A B)) (da : D P Γ a A) :
    ∃ k, k < n ∧ Cover P r Γ A k ∧ Cover P r Γ (B.inst a) n := by
  obtain ⟨X, u, q, dx, le⟩ := h
  obtain ⟨_, p, z⟩ := Conv.join (.trans q.symm c)
  obtain ⟨L, E, rfl, al, be⟩ := z.pi_inv
  obtain ⟨s, t, v, dl, de, ru, cv⟩ := generation (Subject.reduction dx p)
  obtain ⟨_, q₁, q₂⟩ := cv.join
  have eq : v = u := Tm.sort.inj (q₁.fromSort.symm.trans q₂.fromSort)
  subst v
  obtain ⟨lt, l⟩ := order ru
  have g : D P Γ a L := .conv rfl da dl (.red al)
  exact ⟨r s, Nat.lt_of_lt_of_le lt le, ⟨L, s, .red al, dl, Nat.le_refl _⟩,
    ⟨_, t, .red (be.sub (single a)), instantiate de g, Nat.le_trans l le⟩⟩

theorem restrictSpine {args} (order : Ordered P r) (c : Cover P r Γ T n)
    (xs : Spine P (pool P r) Γ T args U) : Spine P (stage P r n) Γ T args U := by
  induction xs with
  | nil q => exact .nil q
  | cons q d g h _ ih =>
    obtain ⟨k, lt, x, y⟩ := step order c q g
    exact .cons q d g (grow lt (lower h x)) (ih y)

theorem model (order : Ordered P r) : Model P (pool P r) where
  reflect := by
    intro Γ m T h
    obtain ⟨_, h⟩ := h
    obtain ⟨n, ⟨X, u, c, d, le⟩, g⟩ := entered h
    intro Δ ρ w args U xs v p
    have cv : Cover P r Δ (T.ren ρ) n := ⟨_, u, convRen c ρ, w.ordinary d, le⟩
    exact g w (restrictSpine order cv xs) p
  accept := by
    intro Γ m T s _ d g
    refine ⟨r s + 1, Or.inr ⟨⟨T, s, .red .refl, d, Nat.le_refl _⟩, ?_⟩⟩
    intro Δ ρ w args U xs v p
    exact g w (xs.mono (fun z => ⟨r s, z⟩)) p

theorem postponement (order : Ordered P r) : EP P :=
  Spines.sufficient (model order)

/- A single application can expose a higher-ranked function when the
    codomain condition is dropped. This is a failure of a bound only. -/
namespace Control

def ranked : Spec Nat where
  ax s t := s = 0 ∧ t = 0
  rule s t u := s < u ∧ t ≤ u

def firstOnly : Spec Nat where
  ax s t := s = 0 ∧ t = 0
  rule s _ u := s + 1 = u

def o : Tm Nat := sort 0
def L := pi o o
def E := pi L o
def outer := pi o E
def identity := lam o (var 0)
def twice := lam o (lam L (app (var 0) (var 1)))
def call := app (app twice o) identity

private theorem typed {P : Spec Nat} {n : Nat} (ax : P.ax 0 0)
    (p : P.rule 0 0 1) (q : P.rule 1 0 2) (r : P.rule 0 2 n) :
    R P [] outer (sort n) ∧ R P [] twice outer ∧ R P [] call o := by
  have h : R P [] o o := .ax ax
  have l : R P [] L (sort 1) := .prod h (.wk h h) p
  have w : R P [o] L (sort 1) := .wk l h
  have e : R P [o] E (sort 2) := .prod w (.wk (.wk h h) w) q
  have t : R P [] outer (sort n) := .prod h e r
  have f : R P [L,o] (app (var 0) (var 1)) o :=
    .app (B := o) (.start w) (.wk (.start h) w)
  have d : R P [] twice outer := .abs (.abs f e) t
  have k : R P [] (app twice o) E := .app (B := E) d h
  exact ⟨t, d, .app (B := o) k (.abs (.start h) l)⟩

theorem rankedEP : EP ranked := postponement (r := id) (fun h => h)

theorem higherOrder :
    ¬ Functions.Disjoint ranked ∧ R ranked [] L (sort 1) ∧ R ranked [] L (sort 3) ∧
    R ranked [] twice outer ∧ R ranked [] call o ∧ Red call o := by
  have ax : ranked.ax 0 0 := ⟨rfl,rfl⟩
  have h : R ranked [] o o := .ax ax
  have p : ranked.rule 0 0 1 := ⟨by decide, by decide⟩
  have q : ranked.rule 1 0 2 := ⟨by decide, by decide⟩
  obtain ⟨_, d, g⟩ := typed (n := 2) ax p q ⟨by decide, by decide⟩
  refine ⟨fun no => no p q, .prod h (.wk h h) p,
    .prod h (.wk h h) ⟨by decide, by decide⟩, d, g, ?_⟩
  exact .trans (.app (g := lam L (app (var 0) o)) .beta .refl)
    (.trans (u := app identity o) .beta .beta)

private theorem productBound {Γ : List (Tm Nat)} {A B : Tm Nat} {n : Nat}
    (c : Cover firstOnly id Γ (pi A B) n) :
    ∃ k, k < n ∧ Cover firstOnly id Γ A k := by
  obtain ⟨X, u, v, g, le⟩ := c
  obtain ⟨_, p, q⟩ := v.join
  obtain ⟨_, _, rfl, ra, _⟩ := p.pi_inv
  obtain ⟨s, _, w, d, _, r, h⟩ := generation (Subject.reduction g q)
  obtain ⟨_, l, k⟩ := h.join
  have eq : w = u := Tm.sort.inj (l.fromSort.symm.trans k.fromSort)
  have lt : s < u := Nat.lt_of_succ_le (Nat.le_of_eq (Eq.trans r eq))
  exact ⟨s, Nat.lt_of_lt_of_le lt le,
    ⟨_, s, .red ra, d, Nat.le_refl _⟩⟩

theorem escape :
    (∀ {s t u}, firstOnly.rule s t u → s < u) ∧ (∀ r, ¬ Ordered firstOnly r) ∧
    R firstOnly [] call o ∧ Cover firstOnly id [] outer 1 ∧
    R firstOnly [] (app twice o) E ∧ ¬ Cover firstOnly id [] E 1 := by
  have ax : firstOnly.ax 0 0 := ⟨rfl,rfl⟩
  obtain ⟨g, h, k⟩ := typed (n := 1) ax rfl rfl rfl
  refine ⟨fun p => Nat.lt_of_succ_le (Nat.le_of_eq p), ?_, k,
    ⟨_, 1, .red .refl, Subject.sound g, Nat.le_refl _⟩, .app (B := E) h (.ax ax), ?_⟩
  · intro r order
    have a := order (s := 0) (t := 2) (u := 1) rfl
    have b := order (s := 1) (t := 0) (u := 2) rfl
    exact Nat.not_lt_of_le a.2 b.1
  · intro c
    obtain ⟨k, p, d⟩ := productBound c
    obtain ⟨j, q, _⟩ := productBound d
    exact Nat.not_lt_zero j (Nat.lt_of_lt_of_le q (Nat.le_of_lt_succ p))

end Control
end FrontierResearch.Ranks
