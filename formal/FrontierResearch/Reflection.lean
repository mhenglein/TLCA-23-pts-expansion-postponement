import FrontierResearch.Uniqueness

namespace FrontierResearch.Reflection
open Tm Regular Collapse Uniqueness
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm Unit)} {Δ : List (Tm S)}
  {m n T U A B : Tm S} {v w X Y : Tm Unit} {ρ : Nat → Nat} {s : S}

/-- A variable inclusion from the one-sort proof into the original
    context, with its declarations checked after erasing sort names. -/
private structure Link (P : Spec S) (Γ : List (Tm Unit)) (Δ : List (Tm S))
    (ρ : Nat → Nat) : Prop where
  valid : Valid P .only Δ
  vars : ∀ {i X}, Lookup Γ i X → ∃ A, Lookup Δ (ρ i) A ∧ erase A = X.ren ρ

private theorem Link.up (l : Link P Γ Δ ρ) (d : R P Δ A (sort s)) (e : erase A = X.ren ρ) :
    Link P (X :: Γ) (A :: Δ) (under ρ) where
  valid := l.valid.extend d
  vars h := by
    cases h with
    | zero =>
      refine ⟨_, .zero, ?_⟩
      simp only [erase] at e ⊢
      rw [renames, e, ren_ren, ren_ren]; rfl
    | succ k =>
      obtain ⟨_, g, eq⟩ := l.vars k
      refine ⟨_, .succ g, ?_⟩
      simp only [erase] at eq ⊢
      rw [renames, eq, ren_ren, ren_ren]; rfl

private theorem Link.drop (l : Link P (X :: Γ) Δ ρ) : Link P Γ Δ (fun i => ρ (i+1)) where
  valid := l.valid
  vars h := by
    obtain ⟨_, g, e⟩ := l.vars (.succ h)
    rw [ren_ren] at e
    exact ⟨_, g, e⟩

private def Lifts (P : Spec S) (Γ : List (Tm Unit)) (v w : Tm Unit) :=
  ∀ ⦃Δ ρ m T⦄, Link P Γ Δ ρ → D P Δ m T → erase m = v.ren ρ →
    ∃ V, R P Δ m V ∧ Conv V T ∧ erase V = w.ren ρ

private theorem Lifts.sorted (g : Lifts P Γ v (sort ())) (l : Link P Γ Δ ρ)
    (d : D P Δ m (sort s)) (e : erase m = v.ren ρ) : R P Δ m (sort s) := by
  obtain ⟨V, h, c, eq⟩ := g l d e
  cases V with
  | sort => cases sortEq c; exact h
  | _ => cases eq

private theorem Lifts.wk (g : Lifts P Γ v w) :
    Lifts P (X :: Γ) (v.ren Nat.succ) (w.ren Nat.succ) := by
  intro Δ ρ m T l d e
  rw [ren_ren] at e ⊢
  exact g l.drop d e

/-- At abstraction the ordinary codomain initially need not have the
    requisite image. First use the domain part of the product induction. -/
private def Domain (P : Spec S) (Γ : List (Tm Unit)) (v : Tm Unit) :=
  ∀ {X Y}, v = pi X Y → Lifts P Γ X (sort ())

private theorem Domain.wk (g : Domain P Γ v) : Domain P (X :: Γ) (v.ren Nat.succ) := by
  intro A B e
  cases v with
  | pi =>
    change pi _ _ = _ at e
    cases e
    exact (g rfl).wk
  | _ => cases e

private theorem lambdaCase (change : Reforms P) (body : Lifts P (X :: Γ) v Y)
    (prod : Lifts P Γ (pi X Y) (sort ())) (dom : Domain P Γ (pi X Y)) :
    Lifts P Γ (lam X v) (pi X Y) := by
  intro Δ ρ m T l d e
  cases m with
  | lam A b =>
    change lam _ _ = lam _ _ at e
    obtain ⟨ea, eb⟩ := Tm.lam.inj e
    cases view d with
    | abs db dp ct =>
      obtain ⟨_, da⟩ := domain dp
      have a := (dom rfl).sorted l da ea
      obtain ⟨E, k, c, eq⟩ := body (l.up a ea) db eb
      obtain ⟨_, p⟩ := change dp (Subject.sound k) c
      have pe : erase (pi A E) = (pi X Y).ren ρ := by
        simp only [erase] at ea eq ⊢
        rw [paint, ea, eq]; rfl
      exact ⟨_, .abs k (prod.sorted l p pe), (piCod A c).trans ct, pe⟩
  | _ => cases e

private theorem applicationCase {f a} (gf : Lifts P Γ f (pi X Y)) (ga : Lifts P Γ a X) :
    Lifts P Γ (app f a) (Y.inst a) := by
  intro Δ ρ m T l d e
  cases m with
  | app h b =>
    change app _ _ = app _ _ at e
    obtain ⟨eh, eb⟩ := Tm.app.inj e
    cases view d with
    | app dh db ct =>
      obtain ⟨V, k, c, eq⟩ := gf l dh eh
      obtain ⟨Z, j, q, _⟩ := ga l db eb
      cases V with
      | pi A B =>
        change pi _ _ = pi _ _ at eq
        obtain ⟨p, r⟩ := piParts c
        obtain ⟨_, av, zv⟩ := Conv.join (.trans p q.symm)
        refine ⟨B.inst b, .app (.reduce rfl k (.pi av .refl)) (.reduce rfl j zv),
          (convSub r (single b)).trans ct, ?_⟩
        simp only [erase] at eq eb ⊢
        rw [instanceEq, (Tm.pi.inj eq).2, eb, ren_inst]
      | _ => cases eq
  | _ => cases e

private theorem liftAll (change : Reforms P) (h : R Delay.P Γ v w) :
    Lifts P Γ v w ∧ Domain P Γ v := by
  induction h with
  | ax =>
    refine ⟨?_, fun e => by cases e⟩
    intro Δ ρ m T l d e
    cases m with
    | sort =>
      cases view d with
      | ax a c => exact ⟨_, l.valid.sorts a, c, rfl⟩
    | _ => cases e
  | start =>
    refine ⟨?_, fun e => by cases e⟩
    intro Δ ρ m T l d e
    cases m with
    | var i =>
      change var i = var _ at e
      cases e
      cases view d with
      | varAt k c =>
        obtain ⟨_, g, eq⟩ := l.vars .zero
        cases lookupEq g k
        exact ⟨_, l.valid.vars g, c, eq⟩
    | _ => cases e
  | wk _ _ i _ => exact ⟨i.1.wk, Domain.wk i.2⟩
  | prod _ _ _ i j =>
    constructor
    · intro Δ ρ m T l d e
      cases m with
      | pi A B =>
        change pi _ _ = pi _ _ at e
        obtain ⟨ea, eb⟩ := Tm.pi.inj e
        cases view d with
        | prod da db rule c =>
          have a := i.1.sorted l da ea
          have b := j.1.sorted (l.up a ea) db eb
          exact ⟨_, .prod a b rule, c, rfl⟩
      | _ => cases e
    · intro A B e; cases e; exact i.1
  | abs _ _ i j => exact ⟨lambdaCase change i.1 j.1 j.2, fun e => by cases e⟩
  | app _ _ i j => exact ⟨applicationCase i.1 j.1, fun e => by cases e⟩
  | conv bad => cases bad
  | reduce _ _ r i =>
    refine ⟨?_, i.2⟩
    intro Δ ρ m T l d e
    obtain ⟨_, k, c, eq⟩ := i.1 l d e
    obtain ⟨_, p, z⟩ := pull (r.ren ρ) eq
    exact ⟨_, .reduce rfl k p, .trans (.symm (.red p)) c, z⟩

private theorem identityLink (h : Valid P .only Δ) : Link P (Δ.map erase) Δ id where
  valid := h
  vars := by
    intro i X g
    rw [Spines.renId]
    clear h
    induction Δ generalizing i X with
    | nil => cases g
    | cons A Δ ih =>
      cases g with
      | zero => exact ⟨_, .zero, renames () _ _⟩
      | succ k =>
        obtain ⟨_, l, rfl⟩ := ih k
        exact ⟨_, .succ l, renames () _ _⟩

private theorem last {k : Mode} (h : Has P k (A :: Δ) m T) :
    ∃ s, Has P k Δ A (sort s) := by
  generalize e : A :: Δ = Ξ at h
  induction h with
  | ax => cases e
  | start d | wk _ d => cases e; exact ⟨_, d⟩
  | prod _ _ _ i _ | app _ _ i _ | conv _ _ _ _ i _ | reduce _ _ _ i => exact i e
  | abs _ _ _ i => exact i e

private theorem restoreContext (change : Reforms P)
    (d : D P Δ m T) (g : R Delay.P (Δ.map erase) v w) : Valid P .only Δ := by
  induction Δ generalizing m T v w with
  | nil => exact ⟨fun a => .ax a, fun h => by cases h⟩
  | cons A Δ i =>
    obtain ⟨s, a⟩ := last d
    obtain ⟨_, b⟩ := last g
    have valid := i a b
    have p := (liftAll change b).1.sorted (identityLink valid) a (Spines.renId _).symm
    exact valid.extend p

theorem reflection (change : Reforms P) : Reflects P := by
  intro Δ m T U d g
  have link := identityLink (restoreContext change d g)
  obtain ⟨V, h, c, eq⟩ := (liftAll change g).1 link d (Spines.renId _).symm
  exact ⟨V, h, c, eq.trans (Spines.renId _)⟩

theorem functional (fn : Functional P) : Reflects P :=
  reflection (functionalReforms fn)

theorem total (all : Products P) : Reflects P :=
  reflection (totalReforms all)

theorem oneSort : Functional Delay.P ∧ Products Delay.P :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => ⟨(), trivial⟩⟩

theorem functionalEP (fn : Functional P) (ep : EP Delay.P) : EP P :=
  transfer (functional fn) ep

theorem totalEP (all : Products P) (ep : EP Delay.P) : EP P :=
  transfer (total all) ep

/-- The same one-element example in any requested universe. -/
private def singleSpec : Spec PUnit.{u+1} := ⟨fun _ _ => True, fun _ _ _ => True⟩

theorem allFunctional : EP Delay.P ↔ ∀ {S : Type u} (P : Spec S), Functional P → EP P := by
  refine ⟨fun ep _ _ fn => functionalEP fn ep, ?_⟩
  intro h
  have k := h singleSpec.{u} ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact contains (o := PUnit.unit) trivial trivial k

theorem allTotal : EP Delay.P ↔ ∀ {S : Type u} (P : Spec S), Products P → EP P := by
  refine ⟨fun ep _ _ all => totalEP all ep, ?_⟩
  intro h
  have k := h singleSpec.{u} (fun _ _ => ⟨PUnit.unit, trivial⟩)
  exact contains (o := PUnit.unit) trivial trivial k

end FrontierResearch.Reflection
