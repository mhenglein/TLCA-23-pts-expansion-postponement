import FrontierResearch.NormalTelescopeIntroduction

namespace FrontierResearch.NormalTelescope
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}
open NormalReturn (arr arrRen)
variable {w v u : Params P} {ψ : Nat → Nat}
variable {M N F G : Tm S} {o : S}

theorem Model.instantiateArg (y : Model w (X :: Δ) B t Y)
    (z : Neutral w Δ a M X) : Model w Δ (B.inst a) t (Y.inst M) := by
  refine ⟨instantiate y.typed z.typed, y.nf.inst z.nf z.head, ?_⟩
  rw [sub_inst]
  exact (y.red.sub (single _)).trans (Root.arg B z.red)

/-- Both representatives at an application must have a non-lambda
    head. The second condition keeps the new assignment normal. -/
theorem applicationCase (r : Rules P e) (test : ClosedSpecializes P e) (d : Locals w Γ Δ)
    (x : Model w Δ A s X) (y : Model w (X :: Δ) B t Y) (g : P.rule s t o)
    (j : D P Γ A (sort s)) (k : D P (A :: Γ) B (sort t)) (l : D P Γ a A)
    (i : Represents P Γ f (pi A B)) (u : Represents P Γ a A) :
    Result w Δ (app f a) (B.inst a) := by
  obtain ⟨v, ρ, F, h, z⟩ := i.castTo r test d (x.product y g) (.prod j k g) (.red .refl)
  apply Result.before h
  have d' := d.moveTo h
  have x' := x.shift d h
  have y' := y.shift (d.more x) h
  rw [move] at y'
  obtain ⟨_, _, M, b, q⟩ := u.castTo r test d' x' j (.red .refl)
  apply Result.before b
  have a' := z.shift d' b
  have t' := y'.shift (d'.more x') b
  rw [move] at t'
  exact completeImage r test (d'.moveTo b) (t := t) (instantiate k l)
    (t'.instantiateArg q) (.app a'.typed q.typed) (.app a'.nf q.nf a'.head)
    (.app a'.red q.red)

/-- Finite normal representatives for all ordinary judgments, with
    both reductions after specialization, uniformly under local binders. -/
theorem represent (r : Rules P e) (test : ClosedSpecializes P e) (h : D P Γ m T) :
    Represents P Γ m T := by
  have p := enrich h
  clear h
  induction p with
  | @ax s t a =>
    intro w Δ d
    have x : Model w Δ (sort s) t (sort s) := ⟨d.tel.valid.sorts a, .sort, .refl⟩
    exact x.image.done
  | start x _ => exact variableCase r test x.forget
  | wk _ _ i _ => exact i.weaken
  | prod _ _ g i j =>
    intro w Δ d
    obtain ⟨_, _, _, _, b, x, y⟩ := representsPair i j d
    exact ⟨_, _, _, _, b, (x.product y g).image⟩
  | abs _ z g _ i j k =>
    intro w Δ d
    obtain ⟨_, _, _, _, b, x, y⟩ := representsPair i j d
    exact Result.before b (lambdaCase r test (d.moveTo b) x y g z.forget k)
  | app u v g _ a i j k l =>
    intro w Δ d
    obtain ⟨_, _, _, _, b, x, y⟩ := representsPair i j d
    exact Result.before b (applicationCase r test (d.moveTo b) x y g
      u.forget v.forget a.forget k l)
  | conv _ a c i j =>
    intro w Δ d
    obtain ⟨_, _, _, b, x⟩ := j.atSort d
    exact Result.before b (conversionCase r test (d.moveTo b) x a.forget i c)

end FrontierResearch.NormalTelescope
