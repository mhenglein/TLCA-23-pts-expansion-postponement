import FrontierResearch.FinitePlan

namespace FrontierResearch.FinitePlan
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m A B T U : Tm S} {s : S}
variable {L K : List (Node S)} {X : Node S → Prop} {x : Node S}

/-- Permit a member of X only if every reduct is a member. -/
def Stable (X : Node S → Prop) (L : List (Node S)) :=
  ∀ ⦃x⦄, x ∈ L → X x → Cone X x

def Covered (P : Spec S) (X : Node S → Prop) (Γ : List (Tm S)) (m T : Tm S) :=
  ∃ U L, Red T U ∧ Plan P Γ m U L ∧ Stable X L

theorem combine (h : Stable X L) (g : Stable X K) : Stable X (L ++ K) :=
  fun _ k => (List.mem_append.mp k).elim (fun a => h a) (fun b => g b)

theorem adjust (h : Covered P X Γ m T) (c : Conv T U) : Covered P X Γ m U := by
  obtain ⟨_, _, r, p, g⟩ := h
  obtain ⟨_, a, b⟩ := Conv.join (c.symm.trans (.red r))
  exact ⟨_, _, a, p.reduce b, g⟩

theorem atSort (h : Covered P X Γ m (sort s)) : ∃ L, Plan P Γ m (sort s) L ∧ Stable X L := by
  obtain ⟨_, _, r, p, g⟩ := h
  cases r.fromSort
  exact ⟨_, p, g⟩

theorem select (X : Node S → Prop) (Γ : List (Tm S)) (B : Tm S) (s : S) :
    ∃ V, Red B V ∧ (X ⟨Γ, V, s⟩ → Cone X ⟨Γ, V, s⟩) := by
  by_cases h : ∃ V, Red B V ∧ ¬ X ⟨Γ, V, s⟩
  · obtain ⟨_, r, n⟩ := h
    exact ⟨_, r, fun k => (n k).elim⟩
  · exact ⟨B, .refl, fun _ _ r => Classical.byContradiction fun k => h ⟨_, r, k⟩⟩

/-- No assumption on X. At an abstraction make the choice *before* returning
    its product. At application retain the original argument in the result. -/
theorem cover (X : Node S → Prop) (d : D P Γ m T) : Covered P X Γ m T := by
  induction m generalizing Γ T with
  | var =>
    cases Uniqueness.view d with
    | varAt l c => exact adjust ⟨_, _, .refl, .get l, fun _ k => by cases k⟩ c
  | sort =>
    cases Uniqueness.view d with
    | ax a c => exact adjust ⟨_, _, .refl, .ax a, fun _ k => by cases k⟩ c
  | pi _ _ i j =>
    cases Uniqueness.view d with
    | prod a b r c =>
      obtain ⟨_, u, h⟩ := atSort (i a)
      obtain ⟨_, v, g⟩ := atSort (j b)
      exact adjust ⟨_, _, .refl, .prod u v r, combine h g⟩ c
  | lam A _ i j =>
    cases Uniqueness.view d with
    | abs b form c =>
      cases Uniqueness.view form with
      | @prod _ q _ _ _ _ a dB r _ =>
        obtain ⟨_, u, h⟩ := atSort (i a)
        obtain ⟨C, _, bc, v, g⟩ := j b
        obtain ⟨_, cv, keep⟩ := select X (A :: Γ) C q
        have bv := bc.trans cv
        refine adjust ⟨_, _, .pi .refl bv, .abs u (v.reduce cv) (Subject.reduction dB bv) r, ?_⟩ c
        intro x k
        rcases List.mem_cons.mp k with rfl | t
        · exact keep
        · exact combine h g t
  | app _ a i j =>
    cases Uniqueness.view d with
    | app f e c =>
      obtain ⟨_, _, r, u, h⟩ := i f
      obtain ⟨_, _, rfl, dom, cod⟩ := r.pi_inv
      obtain ⟨_, _, arg, v, g⟩ := j e
      obtain ⟨_, a₁, a₂⟩ := Conv.join (.trans (.symm (.red dom)) (.red arg))
      exact adjust ⟨_, _, Red.sub cod (single a),
        .app (u.reduce (.pi a₁ .refl)) (v.reduce a₂), combine h g⟩ c

theorem nonvacuous (t : Trap P X) (a : X x) :
    ∃ L, Plan P x.ctx x.term (sort x.level) L ∧ Stable X L ∧ ∃ y ∈ L, Cone X y := by
  obtain ⟨L, p, g⟩ := atSort (cover X (t.2.1 a).1)
  obtain ⟨y, k, b⟩ := t.2.2 a p
  exact ⟨L, p, g, y, k, g k b⟩

theorem unbounded (t : Trap P X) (n : Nat) :
    ∃ x, Cone X x ∧ n < x.ctx.length := by
  suffices step : ∀ ⦃x⦄, X x → ∃ y, Cone X y ∧ x.ctx.length < y.ctx.length by
    induction n with
    | zero =>
      obtain ⟨_, a⟩ := t.1
      obtain ⟨y, b, e⟩ := step a
      exact ⟨y, b, Nat.lt_of_le_of_lt (Nat.zero_le _) e⟩
    | succ n ih =>
      obtain ⟨_, b, e⟩ := ih
      obtain ⟨y, g, u⟩ := step (b .refl)
      exact ⟨y, g, Nat.lt_of_le_of_lt e u⟩
  intro x a
  obtain ⟨_, p, _, y, k, b⟩ := nonvacuous t a
  exact ⟨y, b, deeper p k⟩

theorem hasLambda (t : Trap P X) (a : X x) : 0 < lambdas x.term := by
  obtain ⟨_, p, _, _, k, _⟩ := nonvacuous t a
  rw [← count p]
  exact List.length_pos_of_mem k

end FrontierResearch.FinitePlan
