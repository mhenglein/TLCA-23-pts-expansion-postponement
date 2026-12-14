import FrontierResearch.SortInputsFixed

namespace FrontierResearch.SortInputs
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalReturn (arr)
open Demand (Uses)
universe u
variable {S : Type u} {e p q t : S} {B C U f g b c a m n z : Tm S} {i : Nat} {k : Nat → Bool}

open SupplyReturn (Simple Allowed)

def Q (e : S) := pi (sort e) (pi (sort e) (var 1))
def K (e : S) := pi (sort e) (sort e)
def J (e : S) := lam (Q e) (var 0)
def T₀ (e : S) := arr (Q e) (Q e)
def eta (e : S) := lam (sort e) (lam (sort e) (app (app (var 2) (var 1)) (var 0)))
def expr (e : S) :=
  pi (Q e) (app (app (app (app (var 1) (eta e)) (K e)) (sort e)) (sort e))

theorem whole (e : S) : Whole 2 (Q e) :=
  .step (.step (.last (fun h => by cases NF.var.frozen h)))

theorem nfQ (e : S) : NF (Q e) := .pi .sort (.pi .sort .var)

theorem nfT (e : S) : NF (T₀ e) := .pi (nfQ e) ((nfQ e).ren _)

theorem ok (e : S) : Fits (J e) (T₀ e) :=
  .first (nfQ e) (by simp [Uses]) (whole e)

theorem noShell (B : Tm S) :
    pi (sort e) (var 1) ≠ B.ren Nat.succ := by
  cases B with
  | pi _ C =>
    intro g
    have h := (Tm.pi.inj g).2
    cases C with
    | var i => cases i <;> cases h
    | _ => cases h
  | _ => intro h; cases h

theorem oldChain (e : S) : ¬ NormalReturn.Chain (Q e) := by
  intro h
  generalize r : Q e = U at h
  cases h with
  | leaf _ p => cases r; exact p .refl
  | step _ _ _ => exact noShell _ (Tm.pi.inj r).2

theorem noReady (e : S) : ¬ NormalReturn.Ready (J e) := by
  intro h
  cases h with
  | stop n => exact n rfl
  | more _ _ z =>
    have k : NormalReturn.Ready (lam (sort e) (app (var 0) (var 0))) :=
      z id (lam (sort e) (app (var 0) (var 0)))
    cases k with
    | stop n => exact n rfl
    | more _ t _ => exact t (.inl rfl)

theorem noSimple (e : S) : ¬ Simple i (Q e) := by
  intro h
  generalize r : Q e = U at h
  cases h with
  | leaf _ p => cases r; exact p .refl
  | arrow => exact noShell _ (Tm.pi.inj r).2

theorem notAllowed (e : S) : ¬ Allowed (J e) (T₀ e) := by
  rintro ⟨_, c, h | h | ⟨i, h⟩⟩
  · exact noReady e h
  · cases h.normal.frozen ((nfT e).down c.symm)
    obtain ⟨_, k, t⟩ := h.tail
    have g := congrArg (fun a => a.ren Nat.pred) k
    rw [Thin.lower, Thin.lower] at g
    cases g
    exact oldChain e t
  · cases h.nf.frozen ((nfT e).down c.symm)
    cases i with
    | zero => exact h.base .refl
    | succ => exact noSimple e h.arrowParts.1

theorem noChain (e : S) : ¬ LastCall.Chain (Q e) := by
  intro h
  generalize r : Q e = U at h
  cases h with
  | leaf _ p => cases r; exact p .refl
  | step => exact noShell _ (Tm.pi.inj r).2
  | last _ _ _ p => cases r; exact p .refl

theorem strict (e : S) : ¬ LastCall.Admits (J e) (T₀ e) := by
  rintro (h | ⟨_, c, h⟩)
  · exact notAllowed e h
  cases h.normal.frozen ((nfT e).down c.symm)
  generalize r : T₀ e = U at h
  cases h with
  | first _ _ t =>
    have g := congrArg (fun a => a.ren Nat.pred) (Tm.pi.inj r).2
    rw [Thin.lower, Thin.lower] at g
    cases g
    exact noChain e t
  | rest t =>
    cases t with
    | leaf _ p => cases r; exact p .refl
    | last _ p _ _ | step _ p _ =>
      have k := (Tm.pi.inj r).1
      cases k
      exact p .refl

theorem boundary (e : S) :
    ¬ Admits (ClosedReturn.identity e) (ClosedReturn.H e) := by
  rintro (h | ⟨_, c, h⟩)
  · exact LastCall.boundary e h
  have n : NF (ClosedReturn.H e) := .pi .sort (.pi .var .var)
  have f := h.red (n.down c.symm)
  rcases f.left with u | ⟨_, _, _, _, _, m, v, b, q⟩ | ⟨_, _, _, _, _, g, _⟩
  · exact u rfl
  · cases m
    cases v
    cases b with
    | stop h => exact h rfl
    | more => cases q
  · exact LastCall.noShell _ (Tm.pi.inj g).2

end FrontierResearch.SortInputs
