import FrontierResearch.DependentTransportBinder

namespace FrontierResearch.DependentTransport
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open SupplyReturn (layer layerDev layerPlug layerMono Reaches Allowed)

open SupplyReturn (Engine startEngine)

/-- Normal representatives of subject and assignment. A literal sort
    as assignment may itself lack an axiom. -/
def Done (P : Spec S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∃ v X, Red m v ∧ NF v ∧ Red T X ∧ NF X ∧ R P Γ v X ∧
    ((∃ s, X = sort s) ∨ ∃ s, R P Γ X (sort s))

theorem Done.sorted (d : Done P Γ m (sort s)) :
    ∃ v, Red m v ∧ NF v ∧ R P Γ v (sort s) := by
  obtain ⟨_, _, l, n, r, _, x, _⟩ := d
  cases r.fromSort
  exact ⟨_, l, n, x⟩

theorem Done.earlier (d : Done P Γ m T) (r : Red b m) (c : Conv U T) : Done P Γ b U := by
  obtain ⟨_, _, l, n, w, v, x, u⟩ := d
  exact ⟨_, _, r.trans l, n, v.down (c.trans (.red w)), v, x, u⟩

theorem Done.formed (d : Done P Γ m T) (y : D P Γ T (sort t)) :
    ∃ v X, Red m v ∧ NF v ∧ Red T X ∧ NF X ∧ R P Γ v X ∧ R P Γ X (sort t) := by
  obtain ⟨_, _, l, n, r, q, x, h⟩ := d
  refine ⟨_, _, l, n, r, q, x, ?_⟩
  rcases h with ⟨_, rfl⟩ | ⟨_, g⟩
  · exact Companion.sortAt (valid x) y (.red r)
  · exact q.retype g (Subject.reduction y r)

/-- Carry the assignment as well as the normalized subject through
    one of the three translations. -/
theorem contract (h : Engine P Z Γ σ) (x : R P Z m T) (n : NF m) :
    ∃ v X, Red (m.sub σ) v ∧ NF v ∧ Red (T.sub σ) X ∧ R P Γ v X := by
  cases h with
  | shape g u =>
    exact ⟨_, _, NormalReturn.start _ _ _, SupplyReturn.readyNF u n,
      NormalReturn.start _ _ _, NormalReturn.typed x g⟩
  | chain g u =>
    exact ⟨_, _, NormalReturn.start _ _ _, SupplyReturn.fitsNF u (Subject.sound x) n,
      NormalReturn.start _ _ _, (NormalReturn.chainTyped x g).1⟩
  | @simple i k Ξ g u b =>
    exact ⟨_, _, SupplyReturn.start i k _ _,
      SupplyReturn.NormalAt.all (SupplyReturn.normalAt i) u b (Subject.sound x) n,
      SupplyReturn.start i k _ _, (SupplyReturn.Action.translate (SupplyReturn.action i) x g).1⟩

structure Call (P : Spec S) (Γ : List (Tm S)) (f a A B : Tm S) : Prop where
  fn : NF f
  arg : NF a
  dom : NF A
  cod : NF B
  typed : R P Γ f (pi A B)
  input : R P Γ a A
  sorted : ∃ s, R P Γ (pi A B) (sort s)

theorem Call.openLambda (g : Call P Γ (lam L b) a A B) :
    L = A ∧ NF b ∧ R P (A :: Γ) b B := by
  obtain ⟨_, _, r, x, _⟩ := Repair.generation g.typed
  obtain ⟨_, _, e, l, w⟩ := r.pi_inv
  cases e
  cases g.fn with
  | lam n k =>
    cases n.frozen l
    exact ⟨rfl, k, .reduce rfl x w⟩

theorem Call.allowed (g : Call P Γ f a A B) (u : Allowed a A) :
    Done P Γ (app f a) (B.inst a) := by
  obtain ⟨_, w⟩ := g.sorted
  obtain ⟨_, _, x, y, _⟩ := Pair.form w
  obtain ⟨_, l, k, z⟩ := SupplyReturn.normalize g.dom x y g.cod g.arg g.input (.red .refl) u
  by_cases h : NonLam f
  · exact ⟨_, _, .refl, .app g.fn g.arg h, l, k, .reduce rfl (.app g.typed g.input) l,
      .inr ⟨_, z⟩⟩
  obtain ⟨L, b, rfl⟩ : ∃ L b, f = lam L b := Classical.byContradiction
    (fun o => h (fun eq => o ⟨_, _, eq⟩))
  obtain ⟨rfl, n, p⟩ := g.openLambda
  obtain ⟨_, _, r, v, t, q⟩ := contract (startEngine g.arg g.input g.dom x u) p n
  exact ⟨_, _, .trans .beta r, v, l, k,
    .reduce rfl q (k.down ((Conv.red t).symm.trans (.red l))), .inr ⟨_, z⟩⟩


end FrontierResearch.DependentTransport
