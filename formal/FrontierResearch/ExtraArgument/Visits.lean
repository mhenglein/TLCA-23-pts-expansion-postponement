import FrontierResearch.ExtraArgument.Stages

namespace FrontierResearch.ExtraArgument
open Tm Regular TwinStream
open Loop (Term s arr)
open Delay (P)

/-- The head is an index under y. A visit uses the full compatible closure,
    with a and L in the extended context and X still in the original one. -/
def Visit {S : Type _} (j : Nat) (a L X m : Tm S) : Prop :=
  Red m (pi X (app (app (var j) a) (lam L (var 1))))

inductive Case where
  | plain     -- k X, literal ★
  | packed    -- k (λb. b ★ X y), literal ★
  | changing  -- same code with varying L and two internal contractions

-- D = ΠL:★. ΠX:★. X → ★. A code accepts both projections.
def Dty := pi s (pi s (pi (var 0) s))
def getL := lam s (lam s (lam (var 0) (var 2)))
def getX := lam s (lam s (lam (var 0) (var 1)))
def K : Case → Term
  | .plain => pi s (arr (pi s (var 1)) s)
  | _ => pi (arr Dty s) (arr (arr (app (var 0) getL) (app (var 0) getX)) s)

def code (L X : Term) := lam Dty
  (app (app (app (var 0) (shift1 (shift1 L))) (shift1 (shift1 X))) (var 1))
def argument (p : Case) (L X : Term) : Term :=
  match p with
  | .plain => shift1 X
  | _ => code L X

def next (p : Case) (L : Term) : Term :=
  match p with
  | .changing => pi L s
  | _ => s

def label (p : Case) : Nat → Term
  | 0 => s
  | i+1 => next p (label p i)

def answer (k : Nat) (a M : Term) :=
  app (app (var (k+1)) a) (lam M (var 1))

def body (p : Case) (k : Nat) (L X : Term) : Term :=
  match p with
  | .plain => answer k (shift1 X) s
  | .packed => answer k (code L X) (shift1 L)
  | .changing =>
    app (lam s (shift1 (answer k (code L X) (app (lam s (var 0)) (shift1 L))))) s

def F (p : Case) := lam family (lam s
  (let X := app (var 1) (next p (var 0))
   pi X (body p 2 (var 0) X)))
def W (p : Case) (i : Nat) := app (stream (F p) i) (label p i)

theorem opTyped (p : Case) : R P [K p] (F p) op := by
  have d : R P [] (K p) s := by
    cases p <;> exact Certify.certificate (k := 18) rfl
  cases p <;> exact Certify.sound (k := 24) (valid (Has.start d)) rfl

theorem labelTyped (p : Case) (i : Nat) : R P [K p] (label p i) s := by
  have a : R P [K p] s s := (valid (opTyped p)).sorts trivial
  induction i with
  | zero => exact a
  | succ i ih =>
    cases p with
    | changing => exact .prod ih (.wk a ih) trivial
    | _ => exact a

theorem allR (p : Case) (i : Nat) : R P [K p] (W p i) s :=
  .app (specialized (opTyped p) i) (labelTyped p i)

theorem first (p : Case) (i : Nat) :
    Head (W p i) (pi (W p (i+1)) (body p 0 (label p i) (W p (i+1)))) := by
  refine ((unfoldStream (F p) i).left (label p i)).trans ?_
  refine .cons (.left .root) (.cons .root ?_)
  unfold W
  rw [label]
  generalize stream (F p) (i+1) = t
  generalize label p i = L
  have e : (t.ren Nat.succ).sub (single L) = t := inst_ren_succ _ _
  cases p <;> simp only [e, body, answer, code, next, shift1, inst, sub, sub_ren_succ,
    lift, single, ren, under] <;> try exact .nil
  simp only [ren_ren]
  exact .nil

theorem visits (p : Case) (i : Nat) :
    Visit 1 (argument p (label p i) (W p (i+1))) (shift1 (label p i)) (W p (i+1)) (W p i) := by
  apply (first p i).red.trans
  apply Red.pi .refl
  cases p with
  | plain => cases i <;> exact .refl
  | packed => exact .refl
  | changing =>
    refine Red.trans .beta ?_
    unfold shift1
    rw [inst_ren_succ]
    exact .app .refl (.lam .beta .refl)

end FrontierResearch.ExtraArgument
