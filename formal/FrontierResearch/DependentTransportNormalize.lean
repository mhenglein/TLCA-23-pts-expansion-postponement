import FrontierResearch.DependentTransportRealize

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

theorem combine (x : Done P Γ (f.sub σ) (pi A B)) (y : Done P Γ (a.sub σ) A)
    (u : ¬ Hit P Γ σ (app f a)) : Done P Γ ((app f a).sub σ) (B.inst (a.sub σ)) := by
  obtain ⟨g, _, r, p, l, n, z, h⟩ := x
  obtain ⟨D, C, rfl, w, t⟩ := l.pi_inv
  cases n with
  | pi d c =>
    obtain ⟨v, _, k, q, j, _, b, _⟩ := y
    have m := d.down ((Conv.red j).symm.trans (.red w))
    have s : ∃ s, R P Γ (pi D C) (sort s) := by
      rcases h with ⟨_, e⟩ | h
      · cases e
      · exact h
    have call : Call P Γ g v D C := ⟨p, q, d, c, z, .reduce rfl b m, s⟩
    have e : Done P Γ (app g v) (C.inst v) :=
      Classical.byContradiction (fun bad => u (.root r k call bad))
    exact e.earlier (.app r k) (.red ((Root.arg B k).trans (t.sub (single v))))

/-- Normalize the actual subject and its assigned type simultaneously.
    No assumptions on the intermediate terms of an R proof. -/
theorem normalize (x : D P Z m T) (h : Realized P Z Γ σ) (u : ¬ Hit P Γ σ m) :
    Done P Γ (m.sub σ) (T.sub σ) := by
  induction m generalizing Z Γ σ T with
  | var =>
    cases Uniqueness.view x with
    | varAt l c => exact (h.lookup l).earlier .refl (convSub c σ).symm
  | sort =>
    cases Uniqueness.view x with
    | ax a c =>
      exact ⟨_, _, .refl, .sort, NF.sort.down (convSub c σ).symm, .sort, h.supply.valid.sorts a,
        .inl ⟨_, rfl⟩⟩
  | app f a i j =>
    cases Uniqueness.view x with
    | app g b c =>
      have q := combine (i g h (fun t => u (.left t))) (j b h (fun t => u (.right t))) u
      have l := convSub c σ
      rw [sub_inst] at l
      exact q.earlier .refl l.symm
  | pi A B i j =>
    cases Uniqueness.view x with
    | prod g b rule c =>
      obtain ⟨_, l, n, y⟩ := (i g h (fun t => u (.annotation (.inr rfl) t))).sorted
      have q := h.extend g l n y
      obtain ⟨_, k, v, d⟩ := (j b q (fun t => u (.body (.inr rfl) l n y t))).sorted
      exact ⟨_, _, .pi l k, .pi n v, NF.sort.down (convSub c σ).symm, .sort, .prod y d rule,
        .inl ⟨_, rfl⟩⟩
  | lam A b i j =>
    cases Uniqueness.view x with
    | abs d w c =>
      cases Uniqueness.view w with
      | prod g y rule _ =>
        obtain ⟨_, l, n, a⟩ := (i g h (fun t => u (.annotation (.inl rfl) t))).sorted
        have q := h.extend g l n a
        obtain ⟨_, _, k, v, p, r, z, b⟩ :=
          (j d q (fun t => u (.body (.inl rfl) l n a t))).formed (Regular.transport y q.ordinary)
        have u := Has.prod a b rule
        exact ⟨_, _, .lam l k, .lam n v, (NF.pi n r).down ((convSub c σ).symm.trans
          (.red (.pi l p))), .pi n r, .abs z u, .inr ⟨_, u⟩⟩


end FrontierResearch.DependentTransport
