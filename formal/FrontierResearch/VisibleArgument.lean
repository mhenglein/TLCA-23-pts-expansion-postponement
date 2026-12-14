import FrontierResearch.ActualIdentityFinal
import FrontierResearch.MarkedStopRead

namespace FrontierResearch.VisibleArgument
open Tm Regular
open ExtraArgument.Fixed (NonLam)
open MarkedStop (Hide)
universe u
variable {S : Type u} {e p t : S} {m n f g a b c : Tm S} {σ : Nat → Tm S} {ρ : Nat → Nat}
  {i j k l : Nat}

inductive AtHead (i : Nat) : Tm S → Prop where
  | var : AtHead i (Tm.var i)
  | app {f a : Tm S} : AtHead i f → AtHead i (Tm.app f a)

/-- Only one whole argument must survive at a rigid head.
    None of the other arguments is inspected. -/
inductive Seen (i j : Nat) : Tm S → Prop where
  | here {f : Tm S} : AtHead i f → Seen i j (app f (var j))
  | more {f a : Tm S} : Seen i j f → Seen i j (app f a)

theorem Seen.head (u : Seen i j m) : AtHead i m := by
  induction u with
  | here h => exact .app h
  | more _ p => exact .app p

theorem AtHead.nonLam (u : AtHead i m) : NonLam m := by
  cases u <;> intro _ _ h <;> cases h

theorem AtHead.par (u : AtHead i m) (p : Par m n) : AtHead i n := by
  induction u generalizing n with
  | var => cases p; exact .var
  | app h l =>
    cases p with
    | app a _ => exact .app (l a)
    | beta => exact (h.nonLam rfl).elim

theorem Seen.par (u : Seen i j m) (p : Par m n) : Seen i j n := by
  induction u generalizing n with
  | here h =>
    cases p with
    | app a b => cases b; exact .here (h.par a)
    | beta => exact (h.nonLam rfl).elim
  | more h l =>
    cases p with
    | app a _ => exact .more (l a)
    | beta => exact (h.head.nonLam rfl).elim

theorem Seen.red (u : Seen i j m) (p : Red m n) : Seen i j n :=
  p.preserve (Q := Seen i j) (fun v g => v.par g) u

theorem AtHead.sub (u : AtHead i m) (x : σ i = Tm.var k) : AtHead k (m.sub σ) := by
  induction u with
  | var => rw [Tm.sub, x]; exact .var
  | app _ l => exact .app l

theorem Seen.sub (u : Seen i j m) (x : σ i = Tm.var k) (y : σ j = var l) :
    Seen k l (m.sub σ) := by
  induction u with
  | here h => rw [Tm.sub, Tm.sub, y]; exact .here (h.sub x)
  | more _ z => exact .more z

theorem AtHead.hide (u : AtHead i m) (x : i ≠ k) (h : Hide k m n) : AtHead i n := by
  induction u generalizing n with
  | var => cases h; exact .var
  | app a l =>
    cases h with
    | app b _ => exact .app (l b)
    | hit => cases a; exact (x rfl).elim

theorem Seen.hide (u : Seen i j m) (x : i ≠ k) (h : Hide k m n) : Seen i j n := by
  induction u generalizing n with
  | here a =>
    cases h with
    | app b c => cases c; exact .here (a.hide x b)
    | hit => cases a; exact (x rfl).elim
  | more a l =>
    cases h with
    | app b _ => exact .more (l b)
    | hit => cases a

theorem AtHead.pull (u : AtHead i (m.ren ρ)) : ∃ k, ρ k = i ∧ AtHead k m := by
  induction m with
  | var l => cases u; exact ⟨_, rfl, .var⟩
  | app f _ l _ =>
    cases u with
    | app t =>
      obtain ⟨_, e, g⟩ := l t
      exact ⟨_, e, .app g⟩
  | _ => cases u

theorem Seen.pull (u : Seen i j (m.ren ρ)) :
    ∃ k l, ρ k = i ∧ ρ l = j ∧ Seen k l m := by
  induction m with
  | app f a l _ =>
    rw [ren] at u
    generalize h : a.ren ρ = c at u
    cases u with
    | here t =>
      obtain ⟨_, e, g⟩ := t.pull
      cases a <;> cases h
      exact ⟨_, _, e, rfl, .here g⟩
    | more t =>
      obtain ⟨_, _, e, h, g⟩ := l t
      exact ⟨_, _, e, h, .more g⟩
  | _ => cases u

end FrontierResearch.VisibleArgument
