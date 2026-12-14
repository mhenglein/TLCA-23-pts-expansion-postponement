import FrontierResearch.FailedReturnChain
import FrontierResearch.StationaryArgument

namespace FrontierResearch.LambdaInput
open Tm Regular Uniqueness FinitePlan RequestSupport LocalBodies FailedReturn
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A b B m C T f a : Tm S} {i j k n lo : Nat} {p q t : S} {τ : Nat → Nat}

/-- After any reduction there is a further R sorting. Its sort can change. -/
def Cofinal (P : Spec S) (Γ : List (Tm S)) (m : Tm S) :=
  ∀ ⦃V⦄, Red m V → ∃ U p, Red V U ∧ R P Γ U (sort p)

theorem Cofinal.red (c : Cofinal P Γ m) (h : Red m T) : Cofinal P Γ T :=
  fun _ d => c (h.trans d)

/-- Every reduct of the instance comes from a reduct of B. -/
theorem pull (v : NF a) (l : NonLam a) (d : Red (B.inst a) T) :
    ∃ W, Red B W ∧ T = W.inst a := by
  have safe : ∀ i, StationaryArgument.Inert (single a i) := by
    rintro (_ | i)
    · exact StationaryArgument.ofNormal v l
    · exact StationaryArgument.variableImage i
  apply d.preserve (Q := fun U => ∃ W, Red B W ∧ U = W.inst a) _ ⟨_, .refl, rfl⟩
  rintro _ _ ⟨W, r, rfl⟩ z
  obtain ⟨_, w, rfl⟩ := StationaryArgument.pull W safe z
  exact ⟨_, r.trans w.red, rfl⟩

theorem Cofinal.apply (c : Cofinal P Γ (pi A B)) (g : R P Γ a A)
    (v : NF a) (l : NonLam a) : Cofinal P Γ (B.inst a) := by
  intro T d
  obtain ⟨_, r, rfl⟩ := pull v l d
  obtain ⟨_, _, w, y⟩ := c (.pi .refl r)
  obtain ⟨_, _, rfl, left, right⟩ := w.pi_inv
  obtain ⟨_, z⟩ := codomain y
  exact ⟨_, _, right.sub (single a), instantiate z (.reduce rfl g left)⟩

/-- An R-sorted precursor and an actual R inhabitant at the requested
    reduct. No condition on the context's last declaration. -/
def Bad (P : Spec S) (x : Node S) :=
  ∃ W b, R P x.ctx W (sort x.level) ∧ Red W x.term ∧ R P x.ctx b x.term ∧
    ¬ R P x.ctx x.term (sort x.level)

theorem data {x : Node S} (g : Bad P x) :
    D P x.ctx x.term (sort x.level) ∧ Valid P .only x.ctx ∧
      ¬ R P x.ctx x.term (sort x.level) := by
  obtain ⟨_, _, a', r, _, h⟩ := g
  exact ⟨Subject.reduction (Subject.sound a') r, valid a', h⟩

/-- Keep the precursor and inhabitant while increasing the depth. -/
theorem extend (c : Cone (Bad P) ⟨Γ, C, q⟩) :
    ∃ A, Cone (Bad P) ⟨A :: Γ, C.ren Nat.succ, q⟩ := by
  obtain ⟨W, b, a', r, u, _⟩ := c .refl
  refine ⟨W, ?_⟩
  intro V z
  have d : Red C (V.ren Nat.pred) := by
    have d' := z.ren Nat.pred
    change Red ((C.ren Nat.succ).ren Nat.pred) _ at d'
    rwa [Thin.lower] at d'
  exact ⟨_, _, .wk a' a', (r.ren _).trans z, .reduce rfl (.wk u a') z,
    fun w => (data (c d)).2.2 (Thin.drop (valid a') w z)⟩

theorem start (bad : ¬ EP P) (lo : Nat) :
    ∃ x, Cone (Bad P) x ∧ lo < x.ctx.length := by
  induction lo with
  | zero =>
    obtain ⟨Γ, A, b, B, C, _, _, _, u, r, y, _, no, _⟩ := Repair.obstruction_iff.mp bad
    obtain ⟨_, q, a', w, rule⟩ := Pair.form y
    refine ⟨⟨A :: Γ, C, q⟩, ?_, Nat.succ_pos _⟩
    intro V z
    exact ⟨_, _, w, r.trans z, .reduce rfl u z, fun v => no V z _ (.prod a' v rule)⟩
  | succ _ ih =>
    obtain ⟨⟨Γ, C, q⟩, c, d⟩ := ih
    obtain ⟨_, e⟩ := extend (Γ := Γ) (C := C) (q := q) c
    exact ⟨_, e, Nat.succ_lt_succ d⟩

def Least (P : Spec S) (lo n : Nat) :=
  ∀ r, r < n → ¬ Size (Bad P) lo r

theorem external (min' : Least P lo n) (hi : lo < Γ.length)
    (e : Γ.length = k+n) (v : Valid P .only Γ)
    (h : k ≤ i) (l : Lookup Γ i A) : Cofinal P Γ A := by
  obtain ⟨lt, o⟩ := RequestSupport.lookup l h
  obtain ⟨s, a'⟩ := assigned v l
  intro W d
  apply Classical.byContradiction
  intro no
  have c : Cone (Bad P) ⟨Γ, W, s⟩ := by
    intro U r
    exact ⟨_, _, a', d.trans r, .reduce rfl (v.vars l) (d.trans r),
      fun z => no ⟨_, s, r, z⟩⟩
  exact min' (Γ.length - (k+1)) (by omega)
    ⟨⟨Γ, W, s⟩, k+1, c, o.red d, by change Γ.length = _; omega, hi⟩

theorem head (min' : Least P lo n) (hi : lo < Γ.length) (e : Γ.length = k+n)
    (ok : Clean Γ k τ) (eq : τ i = i) (l : Lookup Γ i T)
    (d : R P Γ (var i) C) : Cofinal P Γ C := by
  suffices c : Cofinal P Γ T from c.red (Pair.varInv d l)
  by_cases y : k ≤ i
  · exact external min' hi e (valid d) y l
  · have z := ok (Nat.lt_of_not_ge y) eq l
    obtain ⟨_, w⟩ := assigned (valid d) l
    intro V a'
    cases z.frozen a'
    exact ⟨_, _, .refl, w⟩

theorem Cofinal.back (c : Cofinal P Γ T) (d : Red m T) : Cofinal P Γ m := by
  intro U r
  obtain ⟨_, u, t'⟩ := ((Conv.red r).symm.trans (.red d)).join
  obtain ⟨_, _, z, y⟩ := c t'
  exact ⟨_, _, u.trans z, y⟩

end FrontierResearch.LambdaInput
