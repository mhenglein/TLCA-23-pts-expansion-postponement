import FrontierResearch.Residual
import FrontierResearch.Delay

namespace FrontierResearch.Layers
open Tm Regular Residual
universe u
section
variable {S : Type u} {P : Spec S} {K H : Family S} {Γ Δ : List (Tm S)}
  {a b m f A B L X Y T U : Tm S} {s : S} {σ : Nat → Tm S} {ρ : Nat → Nat}

/-- Only the exact endpoint of a judgment whose type is a sort is required. -/
def Preserves (P : Spec S) (H : Family S) :=
  ∀ {Γ m T s}, R P Γ m (sort s) → Path H m T → R P Γ T (sort s)

/-- Images may be assigned any old reduct of their substituted declaration. -/
structure Images (P : Spec S) (H : Family S) (Γ Δ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  ok : Valid P .only Δ
  get : ∀ {i A}, Lookup Γ i A → ∃ T, Path H (A.sub σ) T ∧ R P Δ (σ i) T

private theorem Images.tail (e : Images P H (A :: Γ) Δ σ) :
    Images P H Γ Δ (fun i => σ (i+1)) where
  ok := e.ok
  get l := by
    have g := e.get (.succ l)
    rwa [sub_ren _ Nat.succ] at g

private theorem Images.up (e : Images P H Γ Δ σ) (h : R P Δ (A.sub σ) (sort s)) :
    Images P H (A :: Γ) (A.sub σ :: Δ) (lift σ) where
  ok := e.ok.extend h
  get l := by
    cases l with
    | zero =>
      rw [sub_ren_succ]
      exact ⟨_, .refl, .start h⟩
    | succ l =>
      obtain ⟨_, p, v⟩ := e.get l
      rw [sub_ren_succ]
      exact ⟨_, p.ren _, .wk v h⟩

private theorem joinDomain (hf : R P Γ f (pi A B)) (ha : R P Γ a X)
    (p : Red T A) (r : Red T X) :
    ∃ Z, Red A Z ∧ R P Γ f (pi Z B) ∧ R P Γ a Z := by
  obtain ⟨_, u, v⟩ := Conv.join (.trans (.symm (.red p)) (.red r))
  exact ⟨_, u, .reduce rfl hf (.pi u .refl), .reduce rfl ha v⟩

private theorem atSort (g : ∃ T, Path H (sort s) T ∧ R P Γ m T) : R P Γ m (sort s) := by
  obtain ⟨_, p, h⟩ := g
  rwa [p.red.fromSort] at h

theorem replace (old : Preserves P H) (h : R P Γ m T) (e : Images P H Γ Δ σ) :
    ∃ W, Path H (T.sub σ) W ∧ R P Δ (m.sub σ) W := by
  induction h generalizing Δ σ with
  | ax g => exact ⟨_, .refl, e.ok.sorts g⟩
  | start => exact e.get .zero
  | wk _ _ i _ => rw [sub_ren _ Nat.succ, sub_ren _ Nat.succ]; exact i e.tail
  | prod _ _ rule i j =>
    have ha := atSort (i e)
    exact ⟨_, .refl, .prod ha (atSort (j (e.up ha))) rule⟩
  | @abs _ A b B _ _ _ i j =>
    have hp : R P Δ (pi (A.sub σ) (B.sub (lift σ))) _ := atSort (j e)
    obtain ⟨_, ha⟩ := domain hp
    obtain ⟨_, p, hb⟩ := i (e.up ha)
    exact ⟨_, p.cod _, .abs hb (old hp (p.cod _))⟩
  | app _ _ i j =>
    obtain ⟨_, p, hf⟩ := i e
    obtain ⟨_, _, rfl, x, y⟩ := p.product
    obtain ⟨_, r, ha⟩ := j e
    obtain ⟨_, _, f, a⟩ := joinDomain hf ha x.red r.red
    rw [sub_inst]
    exact ⟨_, y.sub _, .app f a⟩
  | reduce _ _ r i =>
    obtain ⟨_, p, g⟩ := i e
    obtain ⟨_, d, w⟩ := p.project (r.sub _)
    exact ⟨_, d, .reduce rfl g w⟩
  | conv bad => cases bad

private theorem plug (old : Preserves P H) (hb : R P (L :: Γ) b B)
    (ha : R P Γ a A) (p : Path H L A) :
    ∃ W, Path H (B.inst a) W ∧ R P Γ (b.inst a) W := by
  apply replace old hb (σ := single a)
  refine ⟨valid ha, ?_⟩
  intro i T l
  cases l with
  | zero =>
    rw [← Tm.inst, inst_ren_succ]
    exact ⟨_, p, ha⟩
  | succ g =>
    rw [← Tm.inst, inst_ren_succ]
    exact ⟨_, .refl, (valid ha).vars g⟩


/-- At a permitted call the argument need only have *some* type
    reached by old contractions from the literal annotation. -/
def Matches (P : Spec S) (H K : Family S) :=
  ∀ {Γ L b A B a}, K.allow L → R P Γ (lam L b) (pi A B) → R P Γ a A →
    ∃ Z, Path H L Z ∧ R P Γ a Z

private theorem contract (old : Preserves P H) (ok : Matches P H K) (l : K.allow L)
    (hf : R P Γ (lam L b) (pi A B)) (ha : R P Γ a A) :
    ∃ W, Path H (B.inst a) W ∧ R P Γ (b.inst a) W := by
  obtain ⟨_, path, h⟩ := ok l hf ha
  obtain ⟨_, _, r, hb, _⟩ := Repair.generation hf
  obtain ⟨_, _, eq, _, d⟩ := r.pi_inv
  cases eq
  obtain ⟨_, q, g⟩ := plug old hb h path
  obtain ⟨_, t, v⟩ := q.project (d.sub (single a))
  exact ⟨_, t, .reduce rfl g v⟩

private structure Env (P : Spec S) (K : Family S) (Γ Δ : List (Tm S)) (ρ : Nat → Nat) : Prop where
  ok : Valid P .only Δ
  get : ∀ {i X}, Lookup Γ i X → ∃ Y, Step K (X.ren ρ) Y ∧ R P Δ (var (ρ i)) Y

private theorem Env.tail (e : Env P K (A :: Γ) Δ ρ) :
    Env P K Γ Δ (fun i => ρ (i+1)) where
  ok := e.ok
  get h := by
    have u := e.get (.succ h)
    rwa [ren_ren] at u

private theorem Env.up (e : Env P K Γ Δ ρ) (p : Step K (A.ren ρ) X)
    (h : R P Δ X (sort s)) : Env P K (A :: Γ) (X :: Δ) (under ρ) where
  ok := e.ok.extend h
  get l := by
    have r (U : Tm S) : (U.ren Nat.succ).ren (under ρ) = (U.ren ρ).ren Nat.succ := by
      rw [ren_ren, ren_ren]; rfl
    cases l with
    | zero =>
      rw [r]
      exact ⟨_, p.ren _, .start h⟩
    | succ g =>
      obtain ⟨_, d, t⟩ := e.get g
      rw [r]
      exact ⟨_, d.ren _, .wk t h⟩

private def Result (P : Spec S) (H K : Family S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∀ {Δ ρ u}, Env P K Γ Δ ρ → Step K (m.ren ρ) u →
    ∃ W, Change K H (T.ren ρ) W ∧ R P Δ u W

private theorem sorted (g : Result P H K Γ m (sort s))
    (e : Env P K Γ Δ ρ) (p : Step K (m.ren ρ) b) : R P Δ b (sort s) := by
  obtain ⟨_, r, h⟩ := g e p
  have d : Red (sort s) _ := r.red
  rwa [d.fromSort] at h

private theorem useApp (i : Result P H K Γ f (pi A B)) (j : Result P H K Γ a A)
    (e : Env P K Γ Δ ρ) (u : Step K (f.ren ρ) m) (v : Step K (a.ren ρ) b) :
    ∃ X Y, Change K H (B.ren (under ρ)) Y ∧ R P Δ m (pi X Y) ∧ R P Δ b X := by
  obtain ⟨_, p, hf⟩ := i e u
  obtain ⟨_, _, rfl, x, y⟩ := p.product
  obtain ⟨_, r, ha⟩ := j e v
  obtain ⟨_, _, t, g⟩ := joinDomain hf ha x.red r.red
  exact ⟨_, _, y, t, g⟩


private theorem roundAux (old : Preserves P H) (ok : Matches P H K) (h : R P Γ m T) :
    Result P H K Γ m T := by
  induction h with
  | ax h =>
    intro _ _ _ e p
    cases p
    exact ⟨_, ⟨_, .sort, .refl⟩, e.ok.sorts h⟩
  | start =>
    intro _ _ _ e p
    cases p
    obtain ⟨_, d, t⟩ := e.get .zero
    exact ⟨_, ⟨_, d, .refl⟩, t⟩
  | wk _ _ i _ =>
    intro _ _ _ e p
    rw [ren_ren] at p ⊢
    exact i e.tail p
  | prod _ _ rule i j =>
    intro _ _ _ e p
    cases p with
    | pi r q =>
      have x := sorted i e r
      exact ⟨_, ⟨_, .sort, .refl⟩, .prod x (sorted j (e.up r x) q) rule⟩
  | abs _ _ i j =>
    intro _ _ _ e p
    cases p with
    | lam r q =>
      -- Form the domain first. Only the old tail of the codomain
      -- change uses preservation outside the induction hypotheses.
      obtain ⟨_, x⟩ := domain (sorted j e (.pi r (.id _)))
      obtain ⟨_, ⟨_, u, v⟩, hb⟩ := i (e.up r x) q
      have hp := sorted j e (.pi r u)
      exact ⟨_, ⟨_, .pi r u, v.cod _⟩, .abs hb (old hp (v.cod _))⟩
  | @app _ f a _ _ _ _ i j =>
    intro Δ ρ u e p
    rw [ren_inst]
    change Step K (app (f.ren ρ) (a.ren ρ)) u at p
    generalize eq : f.ren ρ = g at p
    cases p with
    | app r q =>
      subst g
      obtain ⟨_, _, v, hf, ha⟩ := useApp i j e r q
      exact ⟨_, v.inst q, .app hf ha⟩
    | beta l r q =>
      have fstep : Step K (f.ren ρ) _ := eq.symm ▸ Step.lam (Step.id _) r
      obtain ⟨_, _, v, hf, ha⟩ := useApp i j e fstep q
      obtain ⟨_, u, b⟩ := contract old ok l hf ha
      exact ⟨_, (v.inst q).after u, b⟩
  | reduce _ _ r i =>
    intro _ _ _ e p
    obtain ⟨_, u, g⟩ := i e p
    obtain ⟨_, d, t⟩ := u.project (r.ren _)
    exact ⟨_, d, .reduce rfl g t⟩
  | conv bad => cases bad

theorem round (old : Preserves P H) (ok : Matches P H K) (h : R P Γ m T) (p : Step K m b) :
    ∃ W, Change K H T W ∧ R P Γ b W := by
  have r (x : Tm S) : x.ren id = x := by rw [ren_as_sub]; exact sub_id _
  have e : Env P K Γ Γ id := by
    refine ⟨valid h, ?_⟩
    intro i X g
    rw [r]
    exact ⟨_, .id _, (valid h).vars g⟩
  have t : Step K (m.ren id) b := by rwa [r]
  simpa only [r] using roundAux old ok h e t

theorem extendFamily (old : Preserves P H) (ok : Matches P H K) : Preserves P K := by
  intro Γ m T s h p
  induction p with
  | refl => exact h
  | next u _ i =>
    obtain ⟨_, d, t⟩ := round old ok h u
    rw [d.red.fromSort] at t
    exact i t


def noneAllowed (S : Type u) : Family S :=
  ⟨fun _ => False, fun h _ => h, fun h _ => h⟩

def allAllowed (S : Type u) : Family S :=
  ⟨fun _ => True, fun _ _ => trivial, fun _ _ => trivial⟩

private theorem vacuous (p : Step (noneAllowed S) a b) : b = a := by
  induction p with
  | var | sort => rfl
  | app _ _ i j | lam _ _ i j | pi _ _ i j => rw [i, j]
  | beta h => cases h

theorem base (P : Spec S) : Preserves P (noneAllowed S) := by
  intro Γ m T s h p
  induction p with
  | refl => exact h
  | next p _ i => apply i; rwa [vacuous p]

private theorem full (p : Par a b) : Step (allAllowed S) a b := by
  induction p with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j
  | beta _ _ i j => exact .beta trivial i j

private theorem every (r : Red a b) : Path (allAllowed S) a b := by
  apply r.preserve (Q := fun t => Path (allAllowed S) a t) _ .refl
  exact fun p q => p.trans (.next (full q) .refl)

/-- If the old contractions suffice at all typed calls, the historical
    problem follows with the original expansion restriction. -/
theorem sufficient (old : Preserves P H) (ok : Matches P H (allAllowed S)) : EP P := by
  apply Parallel.criterion.mpr
  intro Γ m T U h p
  obtain ⟨_, q, g⟩ := round old ok h (full p)
  exact ⟨_, _, .refl, q.red, g⟩

theorem criterion : EP P ↔ ∃ H, Preserves P H ∧ Matches P H (allAllowed S) := by
  constructor
  · intro ep
    refine ⟨allAllowed S, ?_, ?_⟩
    · intro Γ m T s h p
      obtain ⟨_, r, g⟩ := Repair.drop (ep _ _ _ (Subject.reduction (Subject.sound h) p.red))
      rwa [r.fromSort] at g
    · intro Γ L b A B a _ hf ha
      obtain ⟨_, _, r, _, _⟩ := Repair.generation hf
      obtain ⟨_, _, e, d, _⟩ := r.pi_inv
      cases e
      exact ⟨_, every d, ha⟩
  · rintro ⟨_, old, ok⟩
    exact sufficient old ok

/-- Every reduct of every instance can be joined using old steps
    on the side of the instance. No termination test is required. -/
def promote (H : Family S) : Family S where
  allow L := ∀ σ T, Red (L.sub σ) T → ∃ Z, Path H (L.sub σ) Z ∧ Red T Z
  sub h τ := by
    intro σ T r
    rw [sub_sub] at r ⊢
    exact h _ _ r
  down h d := by
    intro σ T r
    obtain ⟨_, p, q⟩ := h σ T ((d.sub σ).trans r)
    obtain ⟨_, u, v⟩ := p.project (d.sub σ)
    exact ⟨_, u, q.trans v⟩

theorem promoted (P : Spec S) (H : Family S) : Matches P H (promote H) := by
  intro Γ L b A B a l hf ha
  obtain ⟨_, _, r, _, _⟩ := Repair.generation hf
  obtain ⟨_, _, e, d, _⟩ := r.pi_inv
  cases e
  have t := l var
  rw [sub_id] at t
  obtain ⟨_, p, q⟩ := t _ d
  exact ⟨_, p, .reduce rfl ha q⟩

def layer (S : Type u) : Nat → Family S
  | 0 => noneAllowed S
  | n+1 => promote (layer S n)

theorem layers (P : Spec S) (n : Nat) : Preserves P (layer S n) := by
  induction n with
  | zero => exact base P
  | succ _ i => exact extendFamily i (promoted _ _)

theorem sorts (s : S) (H : Family S) : (promote H).allow (sort s) := by
  intro σ T r
  change Red (sort s) T at r
  cases r.fromSort
  exact ⟨_, .refl, .refl⟩


end

namespace Control
open Delay (P star tower slow feed term result)

/-- All of the C007 examples, with no uniform bound on their type
    delays, can be handled at the second level. -/
private theorem oneTick (n : Nat) : Step (layer Unit 1) (slow (n+1)) (slow n) := by
  have around (k : Nat) {f g : Tm Unit} (d : Step (layer Unit 1) f g) :
      Step (layer Unit 1) (feed k f) (feed k g) := by
    induction k with
    | zero => exact d
    | succ _ i => exact .app i (.id _)
  have peel (k : Nat) (f : Tm Unit) : feed (k+1) f = feed k (app f star) := by
    induction k with
    | zero => rfl
    | succ k i => rw [feed, i]; rfl
  have closed (k : Nat) (σ : Nat → Tm Unit) : (tower k).sub σ = tower k := by
    induction k generalizing σ with
    | zero => rfl
    | succ _ i => simp only [tower, sub, star, i]
  rw [slow, peel, tower, slow]
  apply around
  have r := Step.beta (sorts () (noneAllowed Unit)) (Step.id (tower n)) (Step.id star)
  rw [inst, closed] at r
  exact r

theorem slowAllowed (n : Nat) : (layer Unit 2).allow (slow n) := by
  intro σ T r
  have z : Path (layer Unit 1) (slow n) star := by
    clear r
    induction n with
    | zero => exact .refl
    | succ k i => exact .next (oneTick k) i
  have p := z.sub σ
  obtain ⟨_, u, v⟩ := Conv.join (.trans (.symm (.red r)) (.red p.red))
  have e : Red (sort ()) _ := v
  rw [e.fromSort] at u
  exact ⟨_, p, u⟩

theorem delays (n : Nat) :
    ∃ W, Change (layer Unit 2) (layer Unit 1) (result n) W ∧ R P [] (dev (term n)) W := by
  have step : Step (layer Unit 2) (term n) (dev (term n)) :=
    .lam (.id _) (.beta (slowAllowed n) .var .sort)
  exact round (layers _ 1) (promoted _ _) (Delay.input n) step

-- v : ★, z : v. The annotation (λw:v. ★) z reduces to ★.
def context : List (Tm Unit) := [var 0,star]
def W := app (lam (var 1) star) (var 0)

private theorem stuck {F : Family Unit} {t : Tm Unit} (p : Path F W t) :
    t = W ∨ F.allow (var 1) := by
  generalize eq : W = x at p
  rw [← eq]
  induction p with
  | refl => exact .inl eq.symm
  | next k _ i =>
    cases eq
    cases k with
    | beta l => exact .inr l
    | app f a =>
      cases a
      cases f with
      | lam x b => cases x; cases b; exact i rfl

theorem noVariable (n : Nat) : ¬ (layer Unit n).allow (var 1) := by
  induction n with
  | zero => exact fun h => h
  | succ _ i =>
    intro h
    obtain ⟨_, d, r⟩ := h (fun _ => W) star (.beta (A := var 1) (b := star) (a := var 0))
    rcases stuck d with u | l
    · rw [u] at r
      cases r.fromSort
    · exact i l

private theorem fixedSort {Γ T} (h : R P Γ star T) : T = star := by
  generalize e : star = m at h
  induction h with
  | ax => rfl
  | @wk _ m _ _ _ _ _ i _ =>
    cases m with
    | sort => rw [i rfl]
    | _ => cases e
  | reduce _ _ p i =>
    have r := i e
    rw [r, ← e] at p
    exact p.fromSort.trans e
  | conv bad => cases bad
  | _ => cases e

theorem witness :
    R P context (lam W star) (pi star star) ∧ R P context star star := by
  have s : R P [] star star := .ax trivial
  have v : R P [star] (var 0) star := .start s
  have z : R P context (var 0) (var 1) := .start v
  have a : R P context (var 1) star := .wk v v
  have t : R P context star star := .wk (.wk s s) v
  have f : R P context (lam (var 1) star) (pi (var 1) star) :=
    .abs (.wk t a) (.prod (u := ()) a (.wk t a) trivial)
  have w : R P context W star := .app (B := star) f z
  exact ⟨.reduce rfl (.abs (.wk t w) (.prod (u := ()) w (.wk t w) trivial)) (.pi .beta .refl), t⟩

/-- On this specification no proper substitution-closed family can
    establish the final matching condition on its own. -/
theorem barrier {F : Family Unit} (ok : Matches P F (allAllowed Unit)) :
    ∀ X, F.allow X := by
  obtain ⟨_, p, a⟩ := ok trivial witness.1 witness.2
  rw [fixedSort a] at p
  rcases stuck p with bad | l
  · cases bad
  · intro X
    exact F.sub l (fun _ => X)

theorem noFinite (n : Nat) : ¬ Matches P (layer Unit n) (allAllowed Unit) :=
  fun ok => noVariable n (barrier ok _)

end Control
end FrontierResearch.Layers
