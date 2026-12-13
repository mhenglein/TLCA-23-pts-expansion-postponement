import FrontierResearch.Subject

namespace FrontierResearch.Root
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)} {f a b m A B T U : Tm S} {s : S}

/-- Only direct calls, only after the first root contraction, no context change. -/
def Calls (P : Spec S) :=
  ∀ Γ A b a T U, R P Γ (app (lam A b) a) T → Red (b.inst a) U →
    ∃ V W, Red U V ∧ Red T W ∧ R P Γ V W

theorem necessary (ep : EP P) : Calls P := by
  intro Γ A b a T U h r
  have d := Subject.reduction (Subject.sound h) (Red.trans .beta r)
  obtain ⟨W, q, hw⟩ := Repair.drop (ep _ _ _ d)
  exact ⟨U, W, .refl, q, hw⟩

theorem arg {c : Tm S} (b : Tm S) (r : Red a c) : Red (b.inst a) (b.inst c) :=
  r.preserve (Q := fun t => Red (b.inst a) (b.inst t))
    (fun h p => h.trans ((Par.id b).inst p).red) .refl

theorem fromLam (r : Red (lam A b) T) :
    ∃ X d, T = lam X d ∧ Red A X ∧ Red b d := by
  generalize e : lam A b = m at r
  induction r generalizing A b with
  | refl => exact ⟨_, _, e.symm, .refl, .refl⟩
  | trans _ _ i j =>
    obtain ⟨_, _, rfl, ac, bd⟩ := i e
    obtain ⟨_, _, rfl, cu, dv⟩ := j rfl
    exact ⟨_, _, rfl, ac.trans cu, bd.trans dv⟩
  | lam r s => cases e; exact ⟨_, _, rfl, r, s⟩
  | _ => cases e

theorem fromApp (r : Red (app f a) U) :
    ∃ g c, Red f g ∧ Red a c ∧
      (U = app g c ∨ ∃ X d, g = lam X d ∧ Red (d.inst c) U) := by
  generalize e : app f a = m at r
  induction r generalizing f a with
  | refl => exact ⟨_, _, .refl, .refl, .inl e.symm⟩
  | app r s => cases e; exact ⟨_, _, r, s, .inl rfl⟩
  | beta => cases e; exact ⟨_, _, .refl, .refl, .inr ⟨_, _, rfl, .refl⟩⟩
  | trans _ q i j =>
    obtain ⟨g, c, fg, ac, k⟩ := i e
    rcases k with rfl | ⟨X, d, rfl, p⟩
    · obtain ⟨_, _, gz, cy, k⟩ := j rfl
      exact ⟨_, _, fg.trans gz, ac.trans cy, k⟩
    · exact ⟨_, _, fg, ac, .inr ⟨X, d, rfl, p.trans q⟩⟩
  | _ => cases e

private theorem fromVar {i} (r : Red (var i) T) : T = var i := by
  generalize e : (var i : Tm S) = x at r
  rw [← e]
  induction r with
  | refl => exact e.symm
  | trans _ _ j k => exact k (j e).symm
  | _ => cases e

/-- Each variable image may already have a reduced type. -/
private structure Env (P : Spec S) (Γ Δ : List (Tm S)) (ρ : Nat → Nat) : Prop where
  ok : Valid P .only Δ
  vars : ∀ {i X}, Lookup Γ i X → Repair.Infer P Δ (var (ρ i)) (X.ren ρ)

private def Good (P : Spec S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∀ {Δ ρ U}, Env P Γ Δ ρ → Red (m.ren ρ) U →
    ∃ V W, Red U V ∧ Red (T.ren ρ) W ∧ R P Δ V W

private def Sorted (P : Spec S) (Γ : List (Tm S)) (m : Tm S) (s : S) :=
  Good P Γ m (sort s)

variable {ρ τ : Nat → Nat}

private theorem atSort (g : Sorted P Γ m s) (e : Env P Γ Δ ρ) (r : Red (m.ren ρ) U) :
    ∃ V, Red U V ∧ R P Δ V (sort s) := by
  obtain ⟨V, W, p, q, h⟩ := g e r
  change Red (sort s) W at q
  rw [q.fromSort] at h
  exact ⟨_, p, h⟩

private theorem up_ren (A : Tm S) (ρ : Nat → Nat) :
    (A.ren Nat.succ).ren (under ρ) = (A.ren ρ).ren Nat.succ := by
  rw [ren_ren, ren_ren]; rfl

private theorem extendEnv (e : Env P Γ Δ ρ) (p : Red (A.ren ρ) B) (d : R P Δ B (sort s)) :
    Env P (A :: Γ) (B :: Δ) (under ρ) := by
  refine ⟨e.ok.extend d, ?_⟩
  intro i X k
  cases k with
  | zero =>
    rw [up_ren]
    exact ⟨_, p.ren _, .start d⟩
  | succ l =>
    obtain ⟨_, r, h⟩ := e.vars l
    rw [up_ren]
    exact ⟨_, r.ren _, .wk h d⟩

private def Emb (Γ Δ : List (Tm S)) (ρ : Nat → Nat) :=
  ∀ {i X}, Lookup Γ i X → Lookup Δ (ρ i) (X.ren ρ)

private theorem underEmb (h : Emb Γ Δ ρ) : Emb (A :: Γ) (A.ren ρ :: Δ) (under ρ) := by
  intro i X k
  cases k with
  | zero => rw [up_ren]; exact .zero
  | succ g => rw [up_ren]; exact .succ (h g)

private theorem move (g : Good P Γ m T) (h : Emb Γ Δ ρ) :
    Good P Δ (m.ren ρ) (T.ren ρ) := by
  intro Ξ τ U e r
  rw [ren_ren] at r ⊢
  apply g _ r
  refine ⟨e.ok, ?_⟩
  intro i X k
  have j := e.vars (h k)
  rwa [ren_ren] at j

private theorem shift {X : Tm S} : Emb Γ (X :: Γ) Nat.succ :=
  fun h => .succ h

private theorem reduceType (g : Good P Γ m A) (p : Red A B) : Good P Γ m B := by
  intro Δ ρ U e r
  obtain ⟨V, W, uv, aw, hv⟩ := g e r
  obtain ⟨_, bw, wv⟩ := Conv.join (.trans (.symm (.red (p.ren ρ))) (.red aw))
  exact ⟨V, _, uv, bw, .reduce rfl hv wv⟩

private theorem product {t u} (ga : Sorted P Γ A s) (gb : Sorted P (A :: Γ) B t)
    (rule : P.rule s t u) : Sorted P Γ (pi A B) u := by
  intro Δ ρ U e r
  obtain ⟨_, _, rfl, ra, rb⟩ := Red.pi_inv (A := A.ren ρ) (B := B.ren (under ρ)) r
  obtain ⟨_, p, ha⟩ := atSort ga e ra
  obtain ⟨_, q, hb⟩ := atSort gb (extendEnv e (ra.trans p) ha) rb
  exact ⟨_, _, .pi p q, .refl, .prod ha hb rule⟩

private theorem abstraction {t u} (ga : Sorted P Γ A s) (gB : Sorted P (A :: Γ) B t)
    (rule : P.rule s t u) (gb : Good P (A :: Γ) b B) : Good P Γ (lam A b) (pi A B) := by
  intro Δ ρ U e r
  obtain ⟨_, _, rfl, ra, rb⟩ := fromLam (A := A.ren ρ) (b := b.ren (under ρ)) r
  obtain ⟨_, p, ha⟩ := atSort ga e ra
  have e' := extendEnv e (ra.trans p) ha
  obtain ⟨_, _, q, bw, hb⟩ := gb e' rb
  obtain ⟨_, wz, hz⟩ := atSort gB e' bw
  exact ⟨_, _, .lam p q, .pi (ra.trans p) (bw.trans wz),
    .abs (.reduce rfl hb wz) (.prod ha hz rule)⟩

/-- Follow all requests on one term at a further reduct of its type. -/
def Handles (P : Spec S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∀ {U}, Red m U → ∃ V W, Red U V ∧ Red T W ∧ R P Γ V W

/-- The application case can be proved in the fixed target context. -/
def Combine (P : Spec S) : Prop :=
  ∀ {Γ f a A B}, Handles P Γ f (pi A B) → Handles P Γ a A →
    Handles P Γ (app f a) (B.inst a)

/-- Lift through an application. Split at the first contraction of the outer
    application, even if its head takes many steps to expose a lambda. -/
private theorem applyGood (calls : Calls P) : Combine P := by
  intro Γ f a A B gf ga U r
  obtain ⟨g, c, fg, ac, k⟩ := fromApp r
  obtain ⟨G, D, gG, pd, hg⟩ := gf fg
  obtain ⟨d, W, cd, aw, hd⟩ := ga ac
  obtain ⟨X, Y, rfl, ax, by'⟩ := Red.pi_inv pd
  obtain ⟨Z, xz, wz⟩ := Conv.join (.trans (.symm (.red ax)) (.red aw))
  have h : R P Γ (app G d) (Y.inst d) :=
    .app (.reduce rfl hg (.pi xz .refl)) (.reduce rfl hd wz)
  have out : Red (B.inst a) (Y.inst d) := by
    exact .trans (by'.sub (single _)) (arg _ (ac.trans cd))
  rcases k with rfl | ⟨L, y, rfl, yu⟩
  · exact ⟨_, _, .app gG cd, out, h⟩
  · obtain ⟨_, z, rfl, _, yz⟩ := fromLam gG
    have step : Red (y.inst c) (z.inst d) := .trans (yz.sub (single _)) (arg _ cd)
    obtain ⟨J, uj, zj⟩ := Conv.join (.trans (.symm (.red yu)) (.red step))
    obtain ⟨V, T, jv, ht, hv⟩ := calls _ _ _ _ _ J h zj
    exact ⟨V, T, uj.trans jv, out.trans ht, hv⟩

private def Parts (P : Spec S) (Γ : List (Tm S)) (m : Tm S) :=
  ∀ {A B}, m = pi A B → ∃ s t u, P.rule s t u ∧ Sorted P Γ A s ∧ Sorted P (A :: Γ) B t

private theorem partsWk {X : Tm S} (pm : Parts P Γ m) :
    Parts P (X :: Γ) (m.ren Nat.succ) := by
  intro A B e
  cases m with
  | pi A' B' =>
    change pi _ _ = pi _ _ at e
    cases e
    obtain ⟨s,t,u,k,i,j⟩ := pm rfl
    exact ⟨s,t,u,k,move i shift,move j (underEmb shift)⟩
  | _ => cases e

private theorem allGood (combine : Combine P) (h : R P Γ m T) :
    Good P Γ m T ∧ Parts P Γ m := by
  induction h with
  | ax a =>
    refine ⟨?_, fun e => by cases e⟩
    intro Δ ρ U e r
    cases r.fromSort
    exact ⟨_, _, .refl, .refl, e.ok.sorts a⟩
  | start =>
    refine ⟨?_, fun e => by cases e⟩
    intro Δ ρ U e r
    cases fromVar r
    obtain ⟨_, p, k⟩ := e.vars .zero
    exact ⟨_, _, .refl, p, k⟩
  | wk _ _ ih _ => exact ⟨move ih.1 shift, partsWk ih.2⟩
  | prod _ _ rule i j =>
    refine ⟨product i.1 j.1 rule, ?_⟩
    intro X Y eq
    cases eq
    exact ⟨_, _, _, rule, i.1, j.1⟩
  | abs _ _ i j =>
    obtain ⟨_, _, _, rule, ga, gB⟩ := j.2 rfl
    exact ⟨abstraction ga gB rule i.1, fun e => by cases e⟩
  | @app Γ f a A B _ _ i j =>
    refine ⟨?_, fun e => by cases e⟩
    intro Δ ρ U e r
    rw [ren_inst]
    exact combine (A := A.ren ρ) (B := B.ren (under ρ)) (fun p => i.1 e p) (fun q => j.1 e q) r
  | conv bad => cases bad
  | reduce _ _ r i => exact ⟨reduceType i.1 r, i.2⟩

private theorem renId (a : Tm S) : a.ren id = a := by
  rw [ren_as_sub]; exact sub_id a

theorem follow (calls : Calls P) (h : R P Γ m T) (r : Red m U) :
    ∃ V W, Red U V ∧ Red T W ∧ R P Γ V W := by
  have e : Env P Γ Γ id := by
    refine ⟨valid h, ?_⟩
    intro i X k
    rw [renId]
    exact ⟨_, .refl, (valid h).vars k⟩
  have g := (allGood (applyGood calls) h).1 e (U := U)
  rw [renId, renId] at g
  exact g r

theorem ofCombine (combine : Combine P) : EP P := by
  apply Application.sufficient
  intro Γ Δ f a s U n h r
  have env : Env P Γ Δ id := by
    refine ⟨n.validTarget (valid h), ?_⟩
    intro i X l
    obtain ⟨Y, k, q⟩ := n.lookup l
    rw [renId]
    exact ⟨_, q, (n.validTarget (valid h)).vars k⟩
  have g := atSort (s := s) (m := app f a) (U := U) (allGood combine h).1 env
  rw [renId] at g
  exact g r

theorem sufficient (calls : Calls P) : EP P := ofCombine (applyGood calls)

theorem criterion : EP P ↔ Calls P := ⟨necessary, sufficient⟩

end FrontierResearch.Root
