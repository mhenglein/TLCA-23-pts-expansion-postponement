import FrontierResearch.PredicateHeadSplit

namespace FrontierResearch.PredicateHead
open Tm Regular
open NormalReturn (arr)
open Spines (feed)
open Uniqueness (view piParts)
open PredicateBinder (predTy base)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p q t : S} {A B X T U V F : Tm S}
  {u v a c d f g h w x y : Tm S} {args rest : List (Tm S)} {i j k l : Nat}

inductive Line : Tm S → List (Tm S) → Tm S → Prop where
  | nil {T U : Tm S} : Conv T U → Line T [] U
  | cons {T A B U a : Tm S} {args} :
      Conv T (pi A B) → Line (B.inst a) args U → Line T (a :: args) U

theorem line (d : D P Γ (feed f args) T) : ∃ U, D P Γ f U ∧ Line U args T := by
  induction args generalizing f with
  | nil => exact ⟨_, d, .nil (.red .refl)⟩
  | cons a _ i =>
    obtain ⟨_, g, k⟩ := i (f := app f a) d
    cases view g with
    | app x _ c =>
      refine ⟨_, x, .cons (.red .refl) ?_⟩
      cases k with
      | nil h => exact .nil (c.trans h)
      | cons h v => exact .cons (c.trans h) v

theorem noPi (h : Conv (pi A B) (sort e)) : False := by
  obtain ⟨_, p, q⟩ := h.join
  obtain ⟨_, _, rfl, _⟩ := p.pi_inv
  cases q.fromSort

theorem consume (q : Conv (pi A B) T) (l : Line T args U) (c : Conv U (sort e)) :
    ∃ a rest V, args = a :: rest ∧ Conv (B.inst a) V ∧ Line V rest U := by
  cases l with
  | nil h => exact (noPi ((q.trans h).trans c)).elim
  | cons h v => exact ⟨_, _, _, rfl, convSub (piParts (q.trans h)).2 _, v⟩

theorem arity (v : D P [base e] (feed (var 0) args) T) (c : Conv T (sort e)) :
    ∃ X F a, args = [X,F,a] := by
  obtain ⟨_, d, l⟩ := line v
  cases view d with
  | varAt g k =>
    cases g
    obtain ⟨X, _, _, rfl, i, t⟩ := consume (A := sort e)
      (B := arr (predTy (var 0) e) (predTy (var 0) e)) k l c
    rw [inst, NormalTelescope.arrSub] at i
    obtain ⟨F, _, _, rfl, j, u⟩ := consume i t c
    rw [inst_ren_succ] at j
    obtain ⟨a, _, _, rfl, w, y⟩ := consume j u c
    cases y with
    | nil => exact ⟨_, _, _, rfl⟩
    | cons p => exact (noPi (e := e) (w.trans p).symm).elim

end FrontierResearch.PredicateHead
