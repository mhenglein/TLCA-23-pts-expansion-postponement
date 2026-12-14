import FrontierResearch.SupplyReturnLaws

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalReturn (one up marked markedRen)

def Tracked (i : Nat) (P : Spec S) (Γ : List (Tm S)) (T : Tm S) :=
  Simple i T ∧ ∃ s, R P Γ T (sort s)

structure Env (i : Nat) (P : Spec S) (Γ Δ : List (Tm S)) (k : Nat → Bool)
    (σ : Nat → Tm S) : Prop where
  valid : Valid P .only Δ
  vars : ∀ {j T}, Lookup Γ j T → R P Δ (σ j) (tr i k σ T)
  track : ∀ {j T}, Lookup Γ j T → k j = true → Tracked i P Δ (tr i k σ T)

theorem Env.extend (v : Env i P Γ Δ k σ) (d : R P Δ (tr i k σ A) (sort s)) :
    Env i P (A :: Γ) (tr i k σ A :: Δ) (up k) (lift σ) where
  valid := v.valid.extend d
  vars g := by
    cases g with
    | zero => rw [← shift]; exact .start d
    | succ g => rw [← shift]; exact .wk (v.vars g) d
  track g p := by
    cases g with
    | zero => cases p
    | succ g =>
      obtain ⟨a, _, x⟩ := v.track g p
      rw [← shift]
      exact ⟨a.ren _, _, .wk x d⟩

theorem Env.drop (v : Env i P (A :: Γ) Δ k σ) :
    Env i P Γ Δ (fun j => k (j+1)) (fun j => σ (j+1)) where
  valid := v.valid
  vars g := by
    have t := v.vars (.succ g)
    rwa [weaken] at t
  track g p := by
    have t := v.track (.succ g) p
    rwa [weaken] at t

theorem oneEnv (x : R P Γ a A) (g : Tracked i P Γ A) :
    Env i P (A :: Γ) Γ one (single a) where
  valid := valid x
  vars h := by
    cases h with
    | zero => rw [beneath]; exact x
    | succ w => rw [beneath]; exact (valid x).vars w
  track h p := by
    cases h with
    | zero => rw [beneath]; exact g
    | succ => cases p

def Action (i : Nat) (P : Spec S) :=
  ∀ {Γ f a A B}, Tracked i P Γ (pi A B) → R P Γ f (pi A B) → R P Γ a A →
    R P Γ (fire i true f a) (B.inst a)

theorem Tracked.next (h : Tracked i P Γ (pi A B)) (x : R P Γ a A) :
    Tracked i P Γ (B.inst a) := by
  obtain ⟨g, _, d⟩ := h
  cases i with
  | zero => exact (g.base .refl).elim
  | succ i =>
    obtain ⟨_, _, rfl, b⟩ := g.arrowParts
    obtain ⟨_, v⟩ := codomain d
    refine ⟨?_, _, instantiate v x⟩
    rw [inst_ren_succ]; exact b

theorem Action.translate (h : Action i P) (d : R P Γ m T) (v : Env i P Γ Δ k σ) :
    R P Δ (tr i k σ m) (tr i k σ T) ∧
      (marked k m = true → Tracked i P Δ (tr i k σ T)) := by
  induction d generalizing Δ k σ with
  | ax a => exact ⟨v.valid.sorts a, by intro e; cases e⟩
  | start => exact ⟨v.vars .zero, v.track .zero⟩
  | @wk _ m T _ _ _ _ j _ =>
    rw [weaken, weaken, ← markedRen m (ρ := Nat.succ) (k := fun n => k (n+1))
      (l := k) (fun _ => rfl)]
    exact j v.drop
  | prod _ _ r x y =>
    have t := (x v).1
    exact ⟨.prod t (y (v.extend t)).1 r, by intro e; cases e⟩
  | abs _ _ x y =>
    have t := (y v).1
    obtain ⟨_, g⟩ := domain t
    exact ⟨.abs (x (v.extend g)).1 t, by intro e; cases e⟩
  | @app _ f a A B _ _ j l =>
    obtain ⟨x, g⟩ := j v
    have y := (l v).1
    have z := Law.plug (law i) k σ B a
    rw [tr, walk, NormalReturn.marked]
    cases eq : marked k f with
    | false =>
      rw [off]
      exact ⟨.reduce rfl (.app x y) z, by intro e; cases e⟩
    | true =>
      have b := g eq
      refine ⟨.reduce rfl (h b x y) z, ?_⟩
      intro _
      have u := Tracked.next b y
      rw [u.1.nf.frozen z]
      exact u
  | reduce _ _ r j =>
    obtain ⟨x, g⟩ := j v
    have t := Law.reduce (law i) k σ r
    refine ⟨.reduce rfl x t, ?_⟩
    intro e
    rw [(g e).1.nf.frozen t]
    exact g e
  | conv bad => cases bad

/-- The argument may itself be a function. Replace the possibly
    larger annotation by the normal domain before recurring. -/
theorem action (i : Nat) : Action i P := by
  induction i with
  | zero => intro Γ f a A B _ x y; exact .app x y
  | succ i j =>
    rintro Γ f a A B ⟨g, _, t⟩ x y
    cases f with
    | lam L b =>
      obtain ⟨_, _, r, d, _⟩ := Repair.generation x
      obtain ⟨_, _, eq, l, p⟩ := r.pi_inv
      cases eq
      obtain ⟨s, u⟩ := domain t
      obtain ⟨v, C, rfl, w⟩ := g.arrowParts
      obtain ⟨_, h, m⟩ := move v u (.red l) d
      have z := (w.nf.ren Nat.succ).down (h.conv.symm.trans (.red p))
      have q := (j.translate (.reduce rfl m z) (oneEnv y ⟨v, _, u⟩)).1
      rw [beneath] at q
      rw [contract, inst_ren_succ]
      exact q
    | _ => exact .app x y

end FrontierResearch.SupplyReturn
