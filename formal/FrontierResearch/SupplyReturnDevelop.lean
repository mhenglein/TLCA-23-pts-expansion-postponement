import FrontierResearch.SupplyReturnOrdinary

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalReturn (marked markedRed)

def evolved (σ : Nat → Tm S) (j : Nat) := dev (σ j)

theorem evolvedLift (σ : Nat → Tm S) : evolved (lift σ) = lift (evolved σ) := by
  funext j
  cases j with
  | zero => rfl
  | succ j => exact Development.renames _ _

theorem evolvedOne (a : Tm S) : evolved (single a) = single (dev a) := by
  funext j; cases j <;> rfl

theorem unchanged (v : Ordinary i P Γ Δ k σ) (p : marked k f = false)
    (n : NonLam f) : NonLam (tr i k σ f) := by
  cases f with
  | var j => exact v.plain _ p
  | app g a =>
    rw [tr, walk, show marked k g = false from p, off]
    intro _ _ h; cases h
  | lam => exact (n rfl).elim
  | _ => intro _ _ h; cases h

def AtCall (i : Nat) (P : Spec S) :=
  ∀ {Γ Δ k σ f a A B g c}, Ordinary i P Γ Δ k σ → D P Γ f (pi A B) → D P Γ a A →
    marked k f = true → Red (dev (tr i k σ f)) g → Red (dev (tr i k σ a)) c →
    Red (dev (fire i true (tr i k σ f) (tr i k σ a))) (fire i true g c)

theorem AtCall.all (h : AtCall i P) (v : Ordinary i P Γ Δ k σ) (d : D P Γ m T) :
    Red (dev (tr i k σ m)) (tr i k (evolved σ) (dev m)) := by
  induction m generalizing Γ Δ k σ T with
  | var | sort => exact .refl
  | lam L b j l =>
    cases Uniqueness.view d with
    | abs y w _ =>
      obtain ⟨_, x⟩ := domain w
      have q := l (v.extend x) y
      rw [evolvedLift] at q
      exact .lam (j v x) q
  | pi A B j l =>
    cases Uniqueness.view d with
    | prod x y _ =>
      have q := l (v.extend x) y
      rw [evolvedLift] at q
      exact .pi (j v x) q
  | app f a j l =>
    cases Uniqueness.view d with
    | app x y _ =>
      have r := j v x
      have q := l v y
      have split : (∃ L b, f = lam L b) ∨ NonLam f := by
        cases f with
        | lam => exact .inl ⟨_, _, rfl⟩
        | _ => exact .inr (by intro _ _ e; cases e)
      rcases split with ⟨L, b, rfl⟩ | no
      · obtain ⟨_, _, eq, _, t⟩ := Root.fromLam r
        change lam _ _ = lam _ _ at eq
        cases eq
        simp only [tr, walk, NormalReturn.marked, off, dev]
        exact ((t.sub (single _)).trans (Root.arg _ q)).trans (Law.plug (law i) _ _ _ _)
      · rw [tr, walk, NormalReturn.devApp no, tr, walk]
        cases z : marked k f with
        | true =>
          rw [markedRed z (Par.id _).triangle.red]
          exact h v x y z r q
        | false =>
          rw [off, NormalReturn.devApp (unchanged v z no)]
          exact (Red.app r q).trans (fireRed _ _ _ _)

theorem development (i : Nat) : AtCall i P := by
  induction i with
  | zero =>
    intro Γ Δ k σ f a A B g c v x _ h _ _
    obtain ⟨_, w, t⟩ := spine v x h
    obtain ⟨_, _, _, eq, _⟩ := w.split t
    cases eq
  | succ i j =>
    intro Γ Δ k σ f a A B g c v x y h r q
    generalize eq : tr (i+1) k σ f = m at r ⊢
    cases m with
    | lam L b =>
      obtain ⟨u, _, d⟩ := v.underCall x y h eq
      have z := j.all u d
      rw [evolvedOne] at z
      obtain ⟨_, _, rfl, _, t⟩ := Root.fromLam r
      rw [contract]
      exact z.trans (Law.map (law (i+1)) (p := true) (fun _ => rfl)
        (Red.lam Red.refl t) q)
    | _ => exact (Red.app r q).trans (fireRed _ _ _ _)

end FrontierResearch.SupplyReturn
