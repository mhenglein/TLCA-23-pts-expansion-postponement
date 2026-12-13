import FrontierResearch.Collapse

namespace FrontierResearch.Uniqueness
open Tm Regular Collapse
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {m n T U A B X Y : Tm S} {s t : S}

/-- Generation for D retains the immediate introduction or elimination
    premises and a path to the assigned type. -/
inductive View (P : Spec S) (Γ : List (Tm S)) : Tm S → Tm S → Prop
  | ax {x y : S} {Z : Tm S} : P.ax x y → Conv (sort y) Z → View P Γ (sort x) Z
  | varAt {i : Nat} {W Z : Tm S} : Lookup Γ i W → Conv W Z → View P Γ (var i) Z
  | prod {x y z : S} {L E Z : Tm S} : D P Γ L (sort x) → D P (L :: Γ) E (sort y) →
      P.rule x y z → Conv (sort z) Z → View P Γ (pi L E) Z
  | abs {z : S} {L b E Z : Tm S} : D P (L :: Γ) b E → D P Γ (pi L E) (sort z) →
      Conv (pi L E) Z → View P Γ (lam L b) Z
  | app {f a L E Z : Tm S} : D P Γ f (pi L E) → D P Γ a L →
      Conv (E.inst a) Z → View P Γ (Tm.app f a) Z

theorem view (h : D P Γ m T) : View P Γ m T := by
  induction h with
  | ax a => exact .ax a (.red .refl)
  | start => exact .varAt .zero (.red .refl)
  | prod g k r => exact .prod g k r (.red .refl)
  | abs g k => exact .abs g k (.red .refl)
  | app g k => exact .app g k (.red .refl)
  | reduce bad => cases bad
  | conv _ _ _ c i _ =>
    cases i with
    | ax a p => exact .ax a (p.trans c)
    | varAt d p => exact .varAt d (p.trans c)
    | prod g k r p => exact .prod g k r (p.trans c)
    | abs g k p => exact .abs g k (p.trans c)
    | app g k p => exact .app g k (p.trans c)
  | wk _ hx i _ =>
    cases i with
    | ax a p => exact .ax a (Spines.convRen p Nat.succ)
    | varAt d p => exact .varAt (.succ d) (Spines.convRen p Nat.succ)
    | prod g k r p => exact .prod (.wk g hx) (below k hx) r (Spines.convRen p Nat.succ)
    | abs g k p => exact .abs (below g hx) (.wk k hx) (Spines.convRen p Nat.succ)
    | app g k p =>
      refine .app (.wk g hx) (.wk k hx) ?_
      simpa only [ren_inst] using Spines.convRen p Nat.succ

theorem lookupEq {i} (a : Lookup Γ i A) (b : Lookup Γ i B) : A = B := by
  induction a generalizing B with
  | zero => cases b; rfl
  | succ _ j => cases b with | succ x => rw [j x]

theorem sortEq (c : Conv (sort s) (sort t)) : s = t := by
  obtain ⟨_, p, q⟩ := c.join
  exact Tm.sort.inj (p.fromSort.symm.trans q.fromSort)

theorem piParts (c : Conv (pi A B) (pi X Y)) : Conv A X ∧ Conv B Y := by
  obtain ⟨_, p, q⟩ := c.join
  obtain ⟨_, _, rfl, a, b⟩ := p.pi_inv
  obtain ⟨_, _, e, x, y⟩ := q.pi_inv
  cases e
  exact ⟨.trans (.red a) (.symm (.red x)), .trans (.red b) (.symm (.red y))⟩

theorem piCod (A : Tm S) (c : Conv B Y) : Conv (pi A B) (pi A Y) := by
  obtain ⟨_, p, q⟩ := c.join
  exact .trans (.red (.pi .refl p)) (.symm (.red (.pi .refl q)))

structure Functional (P : Spec S) : Prop where
  ax : ∀ {s t u}, P.ax s t → P.ax s u → t = u
  rule : ∀ {s t u v}, P.rule s t u → P.rule s t v → u = v

theorem unique (fn : Functional P) (g : D P Γ m T) (h : D P Γ m U) : Conv T U := by
  induction m generalizing Γ T U with
  | var =>
    cases view g with
    | varAt a x =>
      cases view h with
      | varAt b y =>
        cases lookupEq a b
        exact x.symm.trans y
  | sort =>
    cases view g with
    | ax a x =>
      cases view h with
      | ax b y =>
        cases fn.ax a b
        exact x.symm.trans y
  | pi A B i j =>
    cases view g with
    | prod a b p x =>
      cases view h with
      | prod d e q y =>
        cases sortEq (i a d)
        cases sortEq (j b e)
        cases fn.rule p q
        exact x.symm.trans y
  | lam A b _ j =>
    cases view g with
    | abs d _ x =>
      cases view h with
      | abs e _ y => exact x.symm.trans ((piCod A (j d e)).trans y)
  | app f a i _ =>
    cases view g with
    | app d _ x =>
      cases view h with
      | app e _ y => exact x.symm.trans ((convSub (piParts (i d e)).2 (single a)).trans y)

/-- It is enough that a compatible body type can replace the codomain
    of an ordinary product. Its result sort need not stay fixed. -/
def Reforms (P : Spec S) : Prop :=
  ∀ {Γ A B b E s}, D P Γ (pi A B) (sort s) → D P (A :: Γ) b E →
    Conv E B → ∃ t, D P Γ (pi A E) (sort t)

theorem sameSort (fn : Functional P) (g : D P Γ m (sort s)) (h : D P Γ n (sort t))
    (c : Conv m n) : s = t := by
  obtain ⟨_, p, q⟩ := c.join
  exact sortEq (unique fn (Subject.reduction g p) (Subject.reduction h q))

theorem functionalReforms (fn : Functional P) : Reforms P := by
  intro Γ A B b E s dp db c
  cases view dp with
  | prod a g p _ =>
    refine ⟨_, .prod a ?_ p⟩
    rcases regular db with ⟨u, rfl⟩ | ⟨u, h⟩
    · obtain ⟨_, l, k⟩ := c.join
      rw [l.fromSort] at k
      exact Subject.reduction g k
    · cases sameSort fn g h c.symm
      exact h

/-- Total product availability is an independent route. No assumption
    on the axiom relation or on uniqueness of results. -/
def Products (P : Spec S) : Prop := ∀ s t, ∃ u, P.rule s t u

theorem totalReforms (all : Products P) : Reforms P := by
  intro Γ A B b E s dp db c
  cases view dp with
  | @prod x y _ _ _ _ a g p _ =>
    rcases regular db with ⟨u, rfl⟩ | ⟨u, h⟩
    · obtain ⟨_, l, k⟩ := c.join
      rw [l.fromSort] at k
      exact ⟨_, .prod a (Subject.reduction g k) p⟩
    · obtain ⟨_, r⟩ := all x u
      exact ⟨_, .prod a h r⟩

end FrontierResearch.Uniqueness
