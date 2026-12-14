import FrontierResearch.LastCallFixed

namespace FrontierResearch.LastCall
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules Tel)
open NormalReturn (one tr call arr)
open Demand (Uses)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p t : S}
  {B U g b c a d n z w : Tm S} {i j : Nat} {k : Nat → Bool}

open SupplyReturn (Simple Allowed)

def Q (e : S) := pi (sort e) (var 0)
def K (e : S) := pi (sort e) (sort e)
def J (e : S) := lam (Q e) (var 0)
def T₀ (e : S) := arr (Q e) (Q e)
def eta (e : S) := lam (sort e) (app (var 1) (var 0))
def expr (e : S) :=
  pi (Q e) (app (app (app (var 1) (eta e)) (K e)) (sort e))

theorem endType (e : S) : Chain (Q e) :=
  .last .sort (fun h => by cases h.fromSort) .var (fun h => by cases NF.var.frozen h)

theorem ok (e : S) : Fits (J e) (T₀ e) :=
  .first (endType e).normal (by simp [Uses]) (endType e)

theorem depends (B : Tm S) : (var 0 : Tm S) ≠ B.ren Nat.succ := by
  cases B with
  | var => intro h; cases h
  | _ => intro h; cases h

theorem oldChain (e : S) : ¬ NormalReturn.Chain (Q e) := by
  intro h
  generalize r : Q e = U at h
  cases h with
  | leaf _ p => cases r; exact p .refl
  | step _ _ _ => exact depends _ (Tm.pi.inj r).2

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
  | arrow => exact depends _ (Tm.pi.inj r).2

theorem strict (e : S) : ¬ Allowed (J e) (T₀ e) := by
  rintro ⟨_, c, h | h | ⟨i, h⟩⟩
  · exact noReady e h
  · cases h.normal.frozen ((ok e).normal.down c.symm)
    obtain ⟨_, k, t⟩ := h.tail
    have g := congrArg (fun a => a.ren Nat.pred) k
    rw [Thin.lower, Thin.lower] at g
    cases g
    exact oldChain e t
  · cases h.nf.frozen ((ok e).normal.down c.symm)
    cases i with
    | zero => exact h.base .refl
    | succ => exact noSimple e h.arrowParts.1

theorem sortedQ (r : Rules P e) (w : Valid P .only Γ) : R P Γ (Q e) (sort e) :=
  .prod (w.sorts r.ax) (.start (w.sorts r.ax)) (r.rule _)

theorem sortedT (r : Rules P e) : R P [] (T₀ e) (sort e) :=
  SingleChange.arrow r (sortedQ r Tel.nil.valid) (sortedQ r Tel.nil.valid)

theorem jType (r : Rules P e) : R P [] (J e) (T₀ e) :=
  .abs (.start (sortedQ r Tel.nil.valid)) (sortedT r)

/-- Applying the translated lambda produces a non-lambda whose type
    is now a product. There is a further application at that type. -/
theorem productAgain (r : Rules P e) :
    R P [Q e] (eta e) (Q e) ∧
    R P [Q e] (call true (eta e) (K e)) (K e) ∧
    R P [Q e] (call true (call true (eta e) (K e)) (sort e)) (sort e) := by
  have d : R P [Q e] (var 0) (Q e) := .start (sortedQ r Tel.nil.valid)
  have x := (valid d).sorts r.ax
  have k : R P [Q e] (K e) (sort e) := .prod x (.wk x x) (r.rule _)
  have j : R P [Q e] (call true (eta e) (K e)) (K e) :=
    .app (B := var 0) d k
  have b : R P (sort e :: [Q e]) (app (var 1) (var 0)) (var 0) :=
    .app (B := var 0) (.wk d x) (.start x)
  exact ⟨.abs b (sortedQ r (valid d)), j, .app (B := sort e) j x⟩

theorem exampleSource (r : Rules P e) :
    NF (expr e) ∧ R P [T₀ e] (expr e) (sort e) := by
  have d : R P [T₀ e] (var 0) (T₀ e) := .start (sortedT r)
  have w := sortedQ r (valid d)
  have g := (valid d).extend w
  have a : R P [Q e, T₀ e] (eta e) (Q e) :=
    SingleChange.longer (Γ := [Q e]) (Δ := [T₀ e]) g (productAgain r).1
  have z : R P [Q e, T₀ e] (app (var 1) (eta e)) (Q e) :=
    .app (B := Q e) (.wk d w) a
  have t : R P [Q e, T₀ e] (K e) (sort e) :=
    .prod (g.sorts r.ax) (.wk (g.sorts r.ax) (g.sorts r.ax)) (r.rule _)
  refine ⟨.pi (endType e).normal (.app (.app (.app .var
    (.lam .sort (.app .var .var ?_)) ?_) (.pi .sort .sort) ?_) .sort ?_),
    .prod w (.app (B := sort e) (.app (B := var 0) z t) (g.sorts r.ax)) (r.rule _)⟩
  all_goals intro _ _ eq; cases eq

theorem exampleResult (r : Rules P e) :
    tr one (single (J e)) (expr e) = pi (Q e) (app (app (var 0) (K e)) (sort e)) ∧
    NF (tr one (single (J e)) (expr e)) ∧
    R P [] (tr one (single (J e)) (expr e)) (sort e) := by
  obtain ⟨n, x⟩ := exampleSource r
  exact ⟨rfl, fitsNF (singleOrdinary (jType r) (.lam (endType e).normal .var) (ok e))
    (Subject.sound x) n, (chainTyped x (chainSingle (jType r) (ok e) (sortedT r))).1⟩

end FrontierResearch.LastCall
