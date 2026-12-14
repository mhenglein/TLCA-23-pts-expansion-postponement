import FrontierResearch.NormalReturnChain
import FrontierResearch.Functions

namespace FrontierResearch.NormalReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A B T L b m n f g a c : Tm S} {s : S}
  {k l : Nat → Bool} {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat}
open SortWitness (NoPi)
open Demand (Uses)

open Uniqueness (view)

/-- Ordinary typing is used only to compare developments. Substitution
    here is the usual simultaneous substitution, before any calls. -/
structure Ordinary (P : Spec S) (Γ Δ : List (Tm S)) (k : Nat → Bool)
    (σ : Nat → Tm S) : Prop where
  map : MapTo P .ordinary Γ Δ σ
  nf : ∀ i, NF (σ i)
  plain : ∀ i, k i = false → NonLam (σ i)
  fits : ∀ {i A}, Lookup Γ i A → k i = true → Fits (σ i) (A.sub σ)

theorem Ordinary.upward (v : Ordinary P Γ Δ k σ) (d : D P Γ A (sort s)) :
    Ordinary P (A :: Γ) (A.sub σ :: Δ) (up k) (lift σ) where
  map := Regular.extend v.map (transport d v.map)
  nf := by
    rintro (_|i)
    · exact .var
    · exact (v.nf i).ren _
  plain := by
    rintro (_|i) z
    · intro _ _ e; cases e
    · exact NonLam.ren (v.plain i z) _
  fits h e := by
    cases h with
    | zero => cases e
    | succ h =>
      rw [sub_ren_succ]
      exact (v.fits h e).rename _

theorem Fits.product {U : Tm S} (h : Fits f U) (c : Conv (pi A B) U) :
    ∃ X Y, Fits f (pi X Y) ∧ Red A X ∧ Red B Y := by
  obtain ⟨_, _, rfl, l, r⟩ := (h.normal.down c).pi_inv
  exact ⟨_, _, h, l, r⟩

/-- Ordinary generation recovers the same chain, up to conversion.
    There is no uniqueness assumption on sorts or product rules. -/
theorem spine (v : Ordinary P Γ Δ k σ) (d : D P Γ m T) (h : marked k m = true) :
    ∃ U, Fits (tr k σ m) U ∧ Conv (T.sub σ) U := by
  induction m generalizing T with
  | var i =>
    cases view d with
    | varAt l c => exact ⟨_, v.fits l h, convSub c.symm σ⟩
  | app f a i _ =>
    cases view d with
    | @app _ _ L E _ x _ c =>
      obtain ⟨_, t, w⟩ := i x h
      obtain ⟨_, _, z, _, q⟩ := t.product w
      obtain ⟨Y, e, b'⟩ := z.tail
      rw [e] at q
      have r := q.sub (single (a.sub σ))
      change Red ((E.sub (lift σ)).inst (a.sub σ)) ((Y.ren Nat.succ).inst (a.sub σ)) at r
      rw [inst_ren_succ, ← sub_inst] at r
      exact ⟨_, .rest b', (convSub c.symm σ).trans (.red r)⟩
  | _ => cases h

theorem notLambda (p : NoPi T) (d : D P Γ a T) : NonLam a := by
  rintro A b rfl
  cases view d with
  | abs _ _ c => exact SortWitness.transferPi p c.symm .refl

theorem Ordinary.commutes (v : Ordinary P Γ Δ k σ) (x : D P Γ f (pi A B))
    (y : D P Γ a A) (h : marked k f = true) (e : tr k σ f = lam L b) :
    dev (b.inst (tr k σ a)) = (dev b).inst (dev (tr k σ a)) := by
  obtain ⟨_, t, w⟩ := spine v x h
  obtain ⟨_, _, z, l, _⟩ := t.product w
  rw [e] at z
  cases z with
  | first _ u _ => exact devInst u _
  | rest c =>
    cases c with
    | leaf _ p => exact (p .refl).elim
    | step _ p _ =>
      have r : NoPi (A.sub σ) := SortWitness.transferPi p (.symm (.red l))
      have g := Subject.reduction (transport y v.map) (start k σ a)
      exact Functions.commutesAt b (fun _ _ => notLambda r g)

theorem smartDev (h : ∀ {L b}, f = lam L b → dev (b.inst a) = (dev b).inst (dev a))
    (x : Red (dev f) g) (y : Red (dev a) c) :
    Red (dev (call true f a)) (call true g c) := by
  cases f with
  | lam L b =>
    obtain ⟨_, _, rfl, _, t⟩ := Root.fromLam x
    rw [call, h rfl]
    exact (t.sub (single _)).trans (Root.arg _ y)
  | _ => exact (Red.app x y).trans (fire _ _ _)

theorem chainDevelop (v : Ordinary P Γ Δ k σ) (d : D P Γ m T) :
    Red (dev (tr k σ m)) (tr k σ (dev m)) := by
  induction m generalizing Γ Δ k σ T with
  | var i =>
    have e := (v.nf i).frozen (Par.id _).triangle.red
    rw [tr, dev, tr, e]
    exact .refl
  | sort => exact .refl
  | lam L b i j =>
    cases view d with
    | abs y w _ =>
      obtain ⟨_, x⟩ := domain w
      exact .lam (i v x) (j (v.upward x) y)
  | pi A B i j =>
    cases view d with
    | prod x y _ _ => exact .pi (i v x) (j (v.upward x) y)
  | app f a i j =>
    cases view d with
    | app x y _ =>
      have r := i v x
      have q := j v y
      have split : (∃ L b, f = lam L b) ∨ NonLam f := by
        cases f with
        | lam => exact .inl ⟨_, _, rfl⟩
        | _ => exact .inr (by intro _ _ e; cases e)
      rcases split with ⟨L, b, rfl⟩ | no
      · obtain ⟨_, _, e, _, t⟩ := Root.fromLam r
        change lam _ _ = lam _ _ at e
        cases e
        exact ((t.sub (single _)).trans (Root.arg _ q)).trans (plug _ _ _ _)
      · rw [tr, devApp no, tr]
        cases z : marked k f with
        | true =>
          rw [markedRed z (Par.id _).triangle.red]
          exact smartDev (v.commutes x y z) r q
        | false =>
          have u : NonLam (tr k σ f) := by
            cases f with
            | var => exact v.plain _ z
            | app g _ =>
              rw [tr, show marked k g = false from z]
              intro _ _ e; cases e
            | lam => exact (no rfl).elim
            | _ => intro _ _ e; cases e
          rw [show call false (tr k σ f) (tr k σ a) = app (tr k σ f) (tr k σ a) from rfl,
            devApp u]
          exact (Red.app r q).trans (fire _ _ _)

end FrontierResearch.NormalReturn
