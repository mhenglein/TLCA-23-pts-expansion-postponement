import FrontierResearch.SortInputsControl

namespace FrontierResearch.SortInputs
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules Tel)
open NormalReturn (one tr)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e t : S} {B f g b a d m n z w : Tm S}

theorem sortedQ (r : Rules P e) (w : Valid P .only Γ) : R P Γ (Q e) (sort e) :=
  by
  have x := w.sorts r.ax
  have y := (valid (Has.start x)).sorts r.ax
  exact .prod x (.prod y (.wk (.start x) y) (r.rule _)) (r.rule _)

theorem sortedT (r : Rules P e) : R P [] (T₀ e) (sort e) :=
  SingleChange.arrow r (sortedQ r Tel.nil.valid) (sortedQ r Tel.nil.valid)

theorem jType (r : Rules P e) : R P [] (J e) (T₀ e) :=
  .abs (.start (sortedQ r Tel.nil.valid)) (sortedT r)

theorem etaType (r : Rules P e) : R P [Q e] (eta e) (Q e) := by
  have d : R P [Q e] (var 0) (Q e) := .start (sortedQ r Tel.nil.valid)
  have x := (valid d).sorts r.ax
  have y := ((valid d).extend x).sorts r.ax
  have f : R P [sort e, Q e] (app (var 1) (var 0)) (pi (sort e) (var 1)) :=
    .app (B := pi (sort e) (var 1)) (.wk d x) (.start x)
  have b : R P [sort e, sort e, Q e] (app (app (var 2) (var 1)) (var 0)) (var 1) :=
    .app (B := var 2) (.wk f y) (.start y)
  exact .abs (.abs b (.prod y (.wk (.start x) y) (r.rule _))) (sortedQ r (valid d))

theorem exampleSource (r : Rules P e) :
    NF (expr e) ∧ R P [T₀ e] (expr e) (sort e) := by
  have d : R P [T₀ e] (var 0) (T₀ e) := .start (sortedT r)
  have w := sortedQ r (valid d)
  have g := (valid d).extend w
  have a : R P [Q e, T₀ e] (eta e) (Q e) :=
    SingleChange.longer (Γ := [Q e]) (Δ := [T₀ e]) g (etaType r)
  have z : R P [Q e, T₀ e] (app (var 1) (eta e)) (Q e) :=
    .app (B := Q e) (.wk d w) a
  have t : R P [Q e, T₀ e] (K e) (sort e) :=
    .prod (g.sorts r.ax) (.wk (g.sorts r.ax) (g.sorts r.ax)) (r.rule _)
  have m : R P [Q e, T₀ e] (app (app (app (var 1) (eta e)) (K e)) (sort e)) (K e) :=
    .app (B := K e) (.app (B := pi (sort e) (var 1)) z t) (g.sorts r.ax)
  refine ⟨.pi (nfQ e) (.app (.app (.app (.app .var
    (.lam .sort (.lam .sort (.app (.app .var .var ?_) .var ?_))) ?_)
    (.pi .sort .sort) ?_) .sort ?_) .sort ?_),
    .prod w (.app (B := sort e) m (g.sorts r.ax)) (r.rule _)⟩
  all_goals intro _ _ eq; cases eq

theorem exampleResult (r : Rules P e) :
    tr one (single (J e)) (expr e) = pi (Q e) (app (app (app (var 0) (K e)) (sort e)) (sort e)) ∧
    NF (tr one (single (J e)) (expr e)) ∧
    R P [] (tr one (single (J e)) (expr e)) (sort e) := by
  obtain ⟨n, x⟩ := exampleSource r
  exact ⟨rfl, fitsNF (singleOrdinary (jType r) (.lam (nfQ e) .var) (ok e))
    (Subject.sound x) n, (chainTyped x (chainSingle (jType r) (ok e))).sort⟩

end FrontierResearch.SortInputs
