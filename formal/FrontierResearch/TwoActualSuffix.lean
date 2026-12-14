import FrontierResearch.TwoActualBody

namespace FrontierResearch.TwoActual
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalTelescope (Rules Tel prod anywhere seven)
open ClosedReturn (Long)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e : S} {E a : Tm S} {σ : Nat → Tm S}
  {i j lo : Nat}

open NormalTelescope (check dummy sevenNF genericSeven checkNF checkSorted dummySort)

def padding (e : S) (lo : Nat) :=
  sh (check e (sort e)) :: dummy e (sort e) :: List.replicate lo (sort e)

def shell (e : S) (lo : Nat) := prod (padding e lo) (seven e)

def locals (e : S) (lo : Nat) (Z : List (Tm S)) (E : Tm S) (σ : Nat → Tm S) :=
  padding e lo ++ [inner e Z E σ]

def content (e : S) (lo : Nat) (Z : List (Tm S)) (E : Tm S) (σ : Nat → Tm S) :=
  pi (inner e Z E σ) (shell e lo)

theorem padded (r : Rules P e) (v : Tel P Γ) (lo : Nat) :
    Tel P (padding e lo ++ Γ) ∧ R P (padding e lo ++ Γ) (seven e) (sort e) := by
  have h : Tel P (List.replicate lo (sort e) ++ Γ) := by
    induction lo with
    | zero => exact v
    | succ i j =>
      rw [List.replicate_succ, List.cons_append]
      exact .cons j .sort (j.valid.sorts r.ax)
  have x := h.valid.sorts r.ax
  have a := dummySort r x
  exact ⟨.cons (.cons h (.pi .sort .sort) a)
    ((checkNF e NF.sort).ren _) (.wk (checkSorted r x) a), genericSeven r x⟩

theorem finish (r : Rules P e) (lo : Nat) :
    R P [] (shell e lo) (sort e) ∧ NF (shell e lo) := by
  have h := padded r Tel.nil lo
  rw [List.append_nil] at h
  exact ⟨SingleChange.packClosed r h.2, h.1.normalProd (sevenNF e)⟩

theorem Input.content (v : Input P e Z E σ) (lo : Nat) :
    R P (TwoActual.pair e Z E) (TwoActual.content e lo Z E σ) (sort e) ∧
    NF (TwoActual.content e lo Z E σ) :=
  ⟨.prod v.sortInner (anywhere (finish v.rules lo).1
    (v.pair.valid.extend v.sortInner)) (v.rules.rule _),
    .pi v.nfInner (finish v.rules lo).2⟩

def domain (e : S) (Z : List (Tm S)) (E : Tm S) := prod (pair e Z E) (sort e)

def run (e : S) (Z : List (Tm S)) (E : Tm S) :=
  ClosedReturn.run (pair e Z E) (args e (prod Z E))

def fn (e : S) (lo : Nat) (Z : List (Tm S)) (E : Tm S) (σ : Nat → Tm S) :=
  NormalTelescope.abs (pair e Z E) (content e lo Z E σ)

def sample (e : S) (lo : Nat) (Z : List (Tm S)) (E : Tm S) (σ : Nat → Tm S) :=
  ClosedReturn.test e (domain e Z E) (lam (domain e Z E) (run e Z E)) (fn e lo Z E σ)

theorem Input.long (v : Input P e Z E σ) (lo : Nat) :
    Long P e lo (domain e Z E) (run e Z E) (TwoActual.fn e lo Z E σ) := by
  have x := padded v.rules (.cons v.pair v.nfInner v.sortInner) lo
  refine ⟨TwoActual.pair e Z E, locals e lo Z E σ, _, Nat.zero_lt_succ _, ?_, ?_, v.pair, v.supply,
    ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · simp [locals, padding]; omega
  · simp [locals, padding]
  · rw [locals, List.append_assoc]; exact x.1
  · rw [locals, List.append_assoc]; exact x.2
  · rw [locals, ClosedReturn.appendLast]; exact (v.content lo).1
  · rw [locals, ClosedReturn.appendLast]; exact (v.content lo).2
  · rw [locals, ClosedReturn.appendLast]; rfl

end FrontierResearch.TwoActual
