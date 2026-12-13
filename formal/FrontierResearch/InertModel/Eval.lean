import FrontierResearch.InertModel.Candidate

namespace FrontierResearch.InertModel
open Tm Regular Root Spines
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)} {ρ τ : Nat → Nat}
  {T A B m n f a : Tm S}

abbrev Values (S : Type u) := Nat → Value S
abbrev raw (e : Values S) (i : Nat) := (e i).tm
abbrev moved (e : Values S) (ρ : Nat → Nat) : Values S := fun i => (e i).move ρ
def add (e : Values S) (v : Value S) : Values S
  | 0 => v
  | i+1 => e i

variable {e : Values S} {v : Value S}

def Sound (P : Spec S) (e : Values S) := ∀ i, Candidate P (e i)

theorem Sound.added (h : Sound P e) (g : Candidate P v) : Sound P (add e v)
  | 0 => g
  | i+1 => h i

theorem Sound.shift (h : Sound P e) (ρ : Nat → Nat) : Sound P (moved e ρ) :=
  fun i => (h i).move ρ

theorem twice (e : Values S) (ρ τ : Nat → Nat) : moved (moved e ρ) τ = moved e (τ ∘ ρ) :=
  funext fun i => (e i).twice ρ τ

theorem once (e : Values S) : moved e id = e :=
  funext fun i => (e i).once

theorem plug (b : Tm S) (e : Values S) (v : Value S) :
    (b.sub (lift (raw e))).inst v.tm = b.sub (raw (add e v)) := by
  rw [inst, sub_sub]
  apply congrArg (fun g => b.sub g)
  funext i
  cases i with
  | zero => rfl
  | succ i => exact inst_ren_succ (raw e i) v.tm

/-- Structural evaluation. The quantified predicates range only over
    actual contexts. At a type binder the second call is on B itself. -/
def eval (P : Spec S) : Tm S → Values S → Value S
  | var i, e => e i
  | pi A B, e => ⟨(pi A B).sub (raw e), fun ρ Δ f =>
      Handles P Δ f (((pi A B).sub (raw e)).ren ρ) ∧
      ∀ {Ξ τ}, Future P Δ Ξ τ → ∀ (v : Value S), Candidate P v →
        D P Ξ v.tm ((A.sub (raw e)).ren (τ ∘ ρ)) →
        (eval P A e).mem (τ ∘ ρ) Ξ v.tm →
        (eval P B (add (moved e (τ ∘ ρ)) v)).mem id Ξ (app (f.ren τ) v.tm)⟩
  | sort s, _ => full P (sort s)
  | app f a, e => full P ((app f a).sub (raw e))
  | lam A b, e => full P ((lam A b).sub (raw e))

theorem underlying (P : Spec S) (T : Tm S) (e : Values S) :
    (eval P T e).tm = T.sub (raw e) := by cases T <;> rfl

theorem before (P : Spec S) (T : Tm S) (ρ : Nat → Nat) (e : Values S) :
    eval P (T.ren ρ) e = eval P T (e ∘ ρ) := by
  induction T generalizing e ρ with
  | var | sort => rfl
  | app f a =>
    exact congrArg (full P) (sub_ren (app f a) ρ (raw e))
  | lam f a =>
    exact congrArg (full P) (sub_ren (lam f a) ρ (raw e))
  | pi A B ih j =>
    have a : (pi A B).ren ρ = pi (A.ren ρ) (B.ren (under ρ)) := rfl
    have b : ∀ (τ : Nat → Nat) (v : Value S),
        add (moved e τ) v ∘ under ρ = add (moved (e ∘ ρ) τ) v := by
      intro τ v; funext i; cases i <;> rfl
    have t : (pi (A.ren ρ) (B.ren (under ρ))).sub (raw e) = (pi A B).sub (raw (e ∘ ρ)) :=
      sub_ren (pi A B) ρ (raw e)
    simp only [a, eval, ih, j, t, b, sub_ren]
    rfl

theorem after (P : Spec S) (T : Tm S) (e : Values S) (ρ : Nat → Nat) :
    eval P T (moved e ρ) = (eval P T e).move ρ := by
  cases T with
  | var => rfl
  | sort s => exact (fullMove P (sort s) ρ).symm
  | app | lam =>
    rw [eval, eval, fullMove, ren_sub]; rfl
  | pi A B =>
    have a := after P A e ρ
    have x (m : Tm S) : m.sub (raw (moved e ρ)) = (m.sub (raw e)).ren ρ :=
      (ren_sub m _ _).symm
    simp only [eval, a, x, twice, Value.move, ren_ren]
    rfl

theorem rawEval (P : Spec S) (e : Values S) (σ : Nat → Tm S) :
    raw (fun i => eval P (σ i) e) = fun i => (σ i).sub (raw e) :=
  funext fun i => underlying P (σ i) e

theorem substitute (P : Spec S) (T : Tm S) (σ : Nat → Tm S) (e : Values S) :
    eval P (T.sub σ) e = eval P T (fun i => eval P (σ i) e) := by
  induction T generalizing σ e with
  | var | sort => rfl
  | app f a =>
    change full P (((app f a).sub σ).sub (raw e)) = full P ((app f a).sub _)
    rw [sub_sub, rawEval]
  | lam f a =>
    change full P (((lam f a).sub σ).sub (raw e)) = full P ((lam f a).sub _)
    rw [sub_sub, rawEval]
  | pi A B i j =>
    have b : ∀ (ρ : Nat → Nat) (v : Value S),
        (fun k => eval P (lift σ k) (add (moved e ρ) v)) =
        add (moved (fun k => eval P (σ k) e) ρ) v := by
      intro ρ v; funext k
      cases k with
      | zero => rfl
      | succ k =>
        change eval P ((σ k).ren Nat.succ) _ = (eval P (σ k) e).move ρ
        rw [before, ← after]; rfl
    have t : (pi (A.sub σ) (B.sub (lift σ))).sub (raw e) =
        (pi A B).sub (raw (fun k => eval P (σ k) e)) := by
      change ((pi A B).sub σ).sub (raw e) = _
      simp only [sub_sub, rawEval]
    change eval P (pi _ _) _ = _
    simp only [eval, t, i, j, b, sub_sub, rawEval]

theorem instanceOf (P : Spec S) (B a : Tm S) (e : Values S) :
    eval P (B.inst a) e = eval P B (add e (eval P a e)) := by
  rw [inst, substitute]
  apply congrArg (eval P B)
  funext i; cases i <;> rfl

end FrontierResearch.InertModel
