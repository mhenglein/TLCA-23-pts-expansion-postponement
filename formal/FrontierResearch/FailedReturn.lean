import FrontierResearch.LocalBodiesDomains

namespace FrontierResearch.FailedReturn
open Tm Regular Uniqueness FinitePlan RequestSupport LocalBodies
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A b B m C T f a : Tm S} {i j k n lo : Nat} {p q t : S} {τ : Nat → Nat}

/-- A source variable outside the external prefix can occur only if its
    lookup has a normal type. No validity of the ignored suffix is used. -/
def Clean (Γ : List (Tm S)) (k : Nat) (τ : Nat → Nat) :=
  ∀ ⦃i W⦄, i < k → τ i = i → Lookup Γ i W → NF W

theorem Clean.next (e : Clean Γ k τ) (nA : NF A) : Clean (A :: Γ) (k+1) (under τ) := by
  intro i W h a l
  cases l with
  | zero => exact nA.ren _
  | succ w => exact (e (Nat.lt_of_succ_lt_succ h) (Nat.succ.inj a) w).ren _

theorem assigned (v : Valid P .only Γ) (l : Lookup Γ i A) : ∃ s, R P Γ A (sort s) := by
  induction l with
  | zero =>
    obtain ⟨_, w⟩ := ProductHead.previous (v.vars .zero)
    exact ⟨_, .wk w w⟩
  | succ _ ih =>
    obtain ⟨_, w⟩ := ProductHead.previous (v.vars .zero)
    obtain ⟨_, a⟩ := ih (valid w)
    exact ⟨_, .wk a w⟩

theorem localVar (e : Clean Γ k τ) (eq : (var i : Tm S).ren τ = var i)
    (h : i < k) : Returns P Γ (var i) := by
  intro Δ A p q t C _ _ _ x d
  cases view (Subject.sound x) with
  | varAt l _ =>
    have u := e h (Tm.var.inj eq) l
    obtain ⟨_, z⟩ := assigned (valid x) l
    cases u.frozen (Pair.varInv x l)
    exact ⟨_, .refl, u.retype z d⟩

/-- These are precisely the positions where we test an actual return:
    an immediate application or a bare variable from the initial prefix. -/
def Test (k : Nat) : Tm S → Prop
  | var i => k ≤ i
  | app _ _ => True
  | _ => False

def SoundAt (P : Spec S) (Γ : List (Tm S)) (k : Nat) : Tm S → Prop
  | sort _ | var _ => True
  | app f a => SoundAt P Γ k f ∧ SoundAt P Γ k a
  | pi A b => SoundAt P Γ k A ∧ SoundAt P (A :: Γ) (k+1) b
  | lam A b => SoundAt P Γ k A ∧ SoundAt P (A :: Γ) (k+1) b ∧
      (Test (k+1) b → Returns P (A :: Γ) b)

theorem infer (d : Domains m) (e : Clean Γ k τ) (eq : m.ren τ = m)
    (h : SoundAt P Γ k m) : Solves P Γ m ∧ (Test k m ∨ Returns P Γ m) := by
  induction m generalizing Γ k τ with
  | var i =>
    by_cases a : k ≤ i
    · exact ⟨variableTerm, .inl a⟩
    · exact ⟨variableTerm, .inr (localVar e eq (Nat.lt_of_not_ge a))⟩
  | sort => exact ⟨sortTerm, .inr (literalBody trivial)⟩
  | app _ _ l r =>
    obtain ⟨x, y⟩ := Tm.app.inj eq
    exact ⟨appTerm (l d.1 e x h.1).1 (r d.2 e y h.2).1, .inl trivial⟩
  | pi _ _ l r =>
    obtain ⟨x, y⟩ := Tm.pi.inj eq
    exact ⟨productTerm (l d.2.1 e x h.1).1 (r d.2.2 (e.next d.1) y h.2).1,
      .inr (literalBody trivial)⟩
  | lam A b l r =>
    obtain ⟨x, y⟩ := Tm.lam.inj eq
    have u := (l d.2.1 e x h.1).1
    obtain ⟨w, c⟩ := r d.2.2 (e.next d.1) y h.2.1
    have z := c.elim h.2.2 id
    refine ⟨lamTerm u w z, .inr (nestedBody ?_ ?_)⟩
    · intro X g; cases d.1.frozen g; exact u
    · intro X g; cases d.1.frozen g; exact ⟨w, z⟩

end FrontierResearch.FailedReturn
