import FrontierResearch.SupplyReturnTyping

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalReturn (one up marked)

open Uniqueness (view)

/-- For ordinary typing the rank witness is needed only up to
    conversion. In the recursive call a lambda's annotation may be
    larger than the actual domain. -/
structure Ordinary (i : Nat) (P : Spec S) (Γ Δ : List (Tm S))
    (k : Nat → Bool) (σ : Nat → Tm S) : Prop where
  map : MapTo P .ordinary Γ Δ σ
  plain : ∀ j, k j = false → NonLam (σ j)
  rank : ∀ {j T}, Lookup Γ j T → k j = true → ∃ X, Simple i X ∧ Conv (T.sub σ) X

theorem Ordinary.extend (v : Ordinary i P Γ Δ k σ) (d : D P Γ A (sort s)) :
    Ordinary i P (A :: Γ) (A.sub σ :: Δ) (up k) (lift σ) where
  map := Regular.extend v.map (transport d v.map)
  plain := by
    rintro (_ | j) p
    · intro _ _ h; cases h
    · exact NonLam.ren (v.plain j p) _
  rank l p := by
    cases l with
    | zero => cases p
    | succ l =>
      obtain ⟨_, u, c⟩ := v.rank l p
      rw [sub_ren_succ]
      exact ⟨_, u.ren _, Spines.convRen c _⟩

theorem oneOrdinary (d : D P Γ a A) (w : Simple i X) (c : Conv A X) :
    Ordinary i P (A :: Γ) Γ one (single a) where
  map := by
    refine ⟨valid d, ?_⟩
    intro j U l
    cases l with
    | zero => rw [← inst, inst_ren_succ]; exact d
    | succ l => rw [← inst, inst_ren_succ]; exact (valid d).vars l
  plain := by
    rintro (_ | j) p
    · cases p
    · intro _ _ h; cases h
  rank l p := by
    cases l with
    | zero => rw [← inst, inst_ren_succ]; exact ⟨_, w, c⟩
    | succ => cases p

theorem Simple.split (w : Simple i X) (c : Conv (pi A B) X) :
    ∃ j D C, i = j+1 ∧ Simple j D ∧ Simple (j+1) C ∧ Red A D ∧ Red B (sh C) := by
  obtain ⟨_, _, rfl, l, r⟩ := (w.nf.down c).pi_inv
  cases i with
  | zero => exact (w.base .refl).elim
  | succ j =>
    obtain ⟨x, _, rfl, y⟩ := w.arrowParts
    exact ⟨_, _, _, rfl, x, y, l, r⟩

theorem spine (v : Ordinary i P Γ Δ k σ) (d : D P Γ m T) (h : marked k m = true) :
    ∃ X, Simple i X ∧ Conv (T.sub σ) X := by
  induction m generalizing T with
  | var j =>
    cases view d with
    | varAt l c =>
      obtain ⟨_, w, t⟩ := v.rank l h
      exact ⟨_, w, (convSub c.symm σ).trans t⟩
  | app f a j _ =>
    cases view d with
    | @app _ _ L E _ x _ c =>
      obtain ⟨_, w, t⟩ := j x h
      obtain ⟨_, _, _, eq, _, g, _, p⟩ := w.split t
      cases eq
      have q := p.sub (single (a.sub σ))
      change Red ((E.sub (lift σ)).inst (a.sub σ)) _ at q
      rw [← sub_inst, ← inst, inst_ren_succ] at q
      exact ⟨_, g, (convSub c.symm σ).trans (.red q)⟩
  | _ => cases h

theorem Ordinary.underCall (v : Ordinary (i+1) P Γ Δ k σ) (x : D P Γ f (pi A B))
    (y : D P Γ a A) (h : marked k f = true) (z : tr (i+1) k σ f = lam L b) :
    Ordinary i P (L :: Δ) Δ one (single (tr (i+1) k σ a)) ∧
    ∃ T, D P (L :: Δ) b T := by
  obtain ⟨_, w, t⟩ := spine v x h
  obtain ⟨_, _, _, eq, u, _, p, _⟩ := w.split t
  cases eq
  have d := Subject.reduction (transport x v.map) (start (i+1) k σ f)
  rw [z] at d
  cases view d with
  | abs m g c =>
    have l := (Uniqueness.piParts c).1
    obtain ⟨_, a'⟩ := domain g
    have r := Subject.reduction (transport y v.map) (start (i+1) k σ a)
    exact ⟨oneOrdinary (.conv rfl r a' l.symm) u (l.trans (.red p)), _, m⟩

end FrontierResearch.SupplyReturn
