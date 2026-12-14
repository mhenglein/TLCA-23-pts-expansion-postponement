import FrontierResearch.DependentSpineRoute

namespace FrontierResearch.DependentSpine
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open LambdaInput (Cofinal)
open NormalTelescope (prod feed skip dummy system)
open NormalReturn (arr)
open SupplyReturn (Raised Suffix Right layer LayerMap)
open SortWitness (NoPi NoSort)
variable {F G : Tm S → Prop} {o h : Nat}
open Uniqueness (Functional view piParts)
open DependentTransport (Matchable)
open DependentDomain (Fit Firm Apart)
open ClosedReturn (Lost)
open Companion (HasOne)
open Demand (Uses)
open TwinStream (Head)
open HeadFrame (mapHead Ready)
variable {J K M N : Nat → Prop} {w : Bool}
open FinitePlan (Node)
variable {z : Site P} {x y : Node S}

/-- A policy selects any actual assignments, product exposure and
    further reduction of the still-open codomain. -/
abbrev Policy (P : Spec S) := ∀ z : Site P, Choice z → Tm S → Prop

def Admissible (g : Policy P) := ∀ z, ∃ c V, Red (Choice.result c) V ∧ g z c V

variable {g : Policy P}

theorem firstProducts : Admissible (P := P)
    (fun _ c V => Head c.X (pi c.input c.result) ∧ V = c.result) := by
  intro z
  obtain ⟨c, l⟩ := z.choose
  exact ⟨c, _, .refl, l, rfl⟩

theorem sortedWhenAvailable : Admissible (P := P)
    (fun z c V => V = c.result ∧
      (Exposure P z.ctx z.fn z.dom z.cod → ∃ t, R P z.ctx (pi c.input c.result) (sort t))) := by
  intro z
  by_cases h : Exposure P z.ctx z.fn z.dom z.cod
  · obtain ⟨_, _, _, x, p, t⟩ := h
    obtain ⟨_, _, y, q, u⟩ := z.fail.both.2
    exact ⟨⟨_, _, _, _, _, _, x, y, t, u, p, q, .refl⟩, _, .refl, rfl, fun _ => ⟨_, t⟩⟩
  obtain ⟨c, _⟩ := z.choose
  exact ⟨c, _, .refl, rfl, fun n => (h n).elim⟩

def LinkCall (g : Policy P) (x y : Node S) :=
  ∃ (z : Site P) (c : Choice z), Route P x z.ctx (app z.fn z.arg) ∧
    Red c.result y.term ∧ g z c y.term ∧ y.ctx = c.Y :: z.ctx ∧
    D P y.ctx y.term (sort y.level) ∧ Lost P y.ctx y.term

def LinkRule (P : Spec S) (x y : Node S) :=
  ∃ Δ A b T U p, Route P x Δ (lam A b) ∧ RuleLoss P Δ A b ∧
    Clash P (A :: Δ) b T y.level ∧ R P (A :: Δ) b U ∧ R P (A :: Δ) U (sort p) ∧
    p ≠ y.level ∧ Red T y.term ∧ Red U y.term ∧ y.ctx = A :: Δ

def Link (g : Policy P) (x y : Node S) := LinkCall g x y ∨ LinkRule P x y

theorem Link.grow (d : Link g x y) : ∃ A Ξ, y.ctx = A :: (Ξ ++ x.ctx) := by
  rcases d with ⟨_, _, r, _, _, e, _⟩|⟨_, _, _, _, _, _, r, _, _, _, _, _, _, _, e⟩
  · obtain ⟨_, l⟩ := r.grow
    exact ⟨_, _, e.trans (congrArg (List.cons _) l)⟩
  · obtain ⟨_, l⟩ := r.grow
    exact ⟨_, _, e.trans (congrArg (List.cons _) l)⟩

theorem Link.deeper (d : Link g x y) : x.ctx.length < y.ctx.length := by
  obtain ⟨_, _, e⟩ := d.grow
  rw [e, List.length_cons, List.length_append]
  omega

theorem Link.functional (d : Link g x y) (f : Functional P ∨ Uniqueness.Products P) :
    LinkCall g x y := by
  rcases d with h|⟨_, _, _, _, _, _, _, v, k, _⟩
  · exact h
  exact (f.elim k.notFunctional v.notTotal).elim

theorem Choice.link (c : Choice z) (r : Route P x z.ctx (app z.fn z.arg))
    (d : Red c.result V) (l : g z c V) :
    ∃ y, LinkCall g x y ∧ Persistent P y := by
  obtain ⟨⟨_, t⟩, k⟩ := c.fresh
  have w := Subject.reduction t d
  have u : Lost P (c.Y :: z.ctx) V := fun h => k (d.trans h)
  exact ⟨⟨_, _, _⟩, ⟨z, c, r, d, l, rfl, w, u⟩, (valid c.arg).extend c.sortedY,
    w, fun h => u h _⟩

theorem advance (p : Admissible g) (h : Missing P x) :
    ∃ y, Link g x y ∧ Persistent P y := by
  obtain ⟨Δ, b, r, a⟩ := h.find
  rcases a with ⟨z, rfl, rfl⟩|⟨A, b, rfl, u⟩
  · obtain ⟨c, _, d, w⟩ := p z
    obtain ⟨y, k, v⟩ := c.link r d w
    exact ⟨y, .inl k, v⟩
  · have saved := u
    obtain ⟨_, _, _, _, _, _, k, _⟩ := u
    obtain ⟨_, _, t, e, w, a, _⟩ := k.alternative
    obtain ⟨_, m, n⟩ := e.join
    exact ⟨⟨_, _, _⟩, .inr ⟨_, _, _, _, _, _, r, saved, k, t, w, a, m, n, rfl⟩,
      valid t, Subject.reduction k.type m,
      fun l => k.bad (.reduce rfl t (n.trans l)) (.red (m.trans l))⟩


def Run (g : Policy P) (x : Node S) :=
  ∃ path : Nat → Node S, path 0 = x ∧
    ∀ i, Link g (path i) (path (i+1)) ∧ Persistent P (path (i+1)) ∧
      x.ctx.length + i + 1 ≤ (path (i+1)).ctx.length

theorem run (p : Admissible g) (h : Missing P x) : Run g x := by
  let Rq := {v : Node S // Missing P v}
  have step (v : Rq) : ∃ w : Rq, Link g v.val w.val ∧ Persistent P w.val := by
    obtain ⟨y, k, z⟩ := advance p v.property
    exact ⟨⟨y, z.missing⟩, k, z⟩
  let path : Nat → Rq := Nat.rec (motive := fun _ => Rq) ⟨x, h⟩ (fun _ v => Classical.choose (step v))
  have u (i : Nat) : Link g (path i).val (path (i+1)).val ∧ Persistent P (path (i+1)).val :=
    Classical.choose_spec (step (path i))
  have len (i : Nat) : x.ctx.length + i ≤ (path i).val.ctx.length := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (u i).1.deeper)
  exact ⟨fun n => (path n).val, rfl, fun i => ⟨(u i).1, (u i).2, len (i+1)⟩⟩

end FrontierResearch.DependentSpine
