import WorldEnv

namespace FrontierResearch.ClosedWorld
open Tm Regular Root
open Spines (Spine feed convRen renId changeH expandH feedRed Stuck neutralStep)
open Alternating (Node Pool Incl usePool)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
open UpperCall (Moves)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M J : Pool S}
  {Γ Δ Ξ Z : List (Tm S)} {ρ τ : Nat → Nat} {j : Nat}
  {X Y A B T U f d k i m n b : Tm S} {xs : List (Tm S)}

open ContextStep (sh)
open NormalTelescope (Plus enrich)
variable {o : S}

theorem readyPi (d : D P Γ A (sort s)) (u : Ready P Γ A (sort s))
    (w : Ready P (A :: Γ) B (sort t)) (y : P.rule s t o) :
    Ready P Γ (pi A B) (sort o) := by
  intro Δ σ a
  apply atSort
  intro V path
  obtain ⟨_, _, rfl, p, q⟩ := Red.pi_inv (A := A.sub σ) (B := B.sub (lift σ)) path
  obtain ⟨_, l, x⟩ := u.sorted a p
  obtain ⟨_, j, z⟩ := w.sorted (a.up d (u.good a) (p.trans l) x) q
  exact ⟨_, _, .pi l j, .refl, .prod x z y⟩

theorem readyLam (d : D P Γ A (sort s)) (u : Ready P Γ A (sort s))
    (w : Ready P (A :: Γ) B (sort t)) (y : P.rule s t o)
    (z : Ready P (A :: Γ) b B) : Ready P Γ (lam A b) (pi A B) := by
  intro Δ σ a xs T path last
  cases path with
  | nil c =>
    intro V r
    refine changeH ?_ c r
    intro W step
    obtain ⟨_, _, rfl, p, q⟩ := fromLam (A := A.sub σ) (b := b.sub (lift σ)) step
    obtain ⟨_, l, g⟩ := u.sorted a p
    have f := a.up d (u.good a) (p.trans l) g
    obtain ⟨_, _, j, h, x⟩ := (z f).empty (.inl (w.good f)) q
    obtain ⟨_, m, t⟩ := w.sorted f h
    exact ⟨_, _, .lam l j, .pi (p.trans l) (h.trans m),
      .abs (.reduce rfl x m) (.prod g t y)⟩
  | @cons _ i X Y _ rest _ c _ _ use suffix =>
    obtain ⟨l, j⟩ := Uniqueness.piParts (A := A.sub σ) (B := B.sub (lift σ)) c
    have e := a.add (convertLow use (transport d a.ordinary) l.symm)
    have k : Check P (low P) Δ (b.sub (plug σ i)) (B.sub (plug σ i)) := z e
    rw [plugged, plugged] at k
    intro V r
    exact expandH (k (suffix.change (convSub j (Tm.single i))) last) (feedRed .beta rest) r

theorem readyApp (ok : Incl (high P) (low P)) (x : D P Γ A (sort s))
    (y : D P (A :: Γ) B (sort t)) (g : P.rule s t o) (z : D P Γ d A)
    (u : Ready P Γ A (sort s)) (w : Ready P Γ f (pi A B)) (j : Ready P Γ d A) :
    Ready P Γ (app f d) (B.inst d) := by
  intro Δ σ a
  rw [sub_inst]
  have h := transport z a.ordinary
  have v : Upper P Δ (d.sub σ) (A.sub σ) :=
    ⟨h, ⟨s, transport x a.ordinary⟩, u.good a, j.safe a⟩
  have l := ok v
  intro xs T p last V r
  exact w a (.cons (.red .refl) (transport (.prod x y g) a.ordinary) h l p) last r

theorem fundamental (ok : Incl (high P) (low P)) (h : Plus P Γ m T) : Ready P Γ m T := by
  induction h with
  | ax x =>
    intro Δ σ a
    exact atSort (stableNF .sort (a.ok.valid.sorts x))
  | start =>
    intro Δ σ a
    exact (included P (a.vars .zero)).safe.here a.ok
  | wk _ _ i _ =>
    intro Δ σ a
    unfold sh
    rw [sub_ren, sub_ren]
    exact i a.tail
  | prod d _ g u w => exact readyPi d.forget u w g
  | abs d _ g _ u w z => exact readyLam d.forget u w g z
  | app x y g _ z u _ w j => exact readyApp ok x.forget y.forget g z.forget u w j
  | conv _ _ c i _ =>
    intro Δ σ a
    exact (i a).change (convSub c σ)


end FrontierResearch.ClosedWorld
