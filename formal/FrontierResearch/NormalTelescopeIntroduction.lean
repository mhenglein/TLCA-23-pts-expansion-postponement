import FrontierResearch.NormalTelescopeNeutral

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

theorem Image.weaken (i : Image w Δ m T M X) (z : R P (Δ ++ w.ctx) Y (sort s)) :
    Image w (Y :: Δ) (sh m) (sh T) (sh M) (sh X) := by
  refine ⟨.wk i.typed z, i.nm.ren _, i.nx.ren _, ?_, ?_, ?_, ?_⟩
  · unfold sh; rw [lifted, sub_ren_succ]; exact i.subj.ren _
  · unfold sh; rw [lifted, sub_ren_succ]; exact i.ty.ren _
  · intro p h
    have eq : T = sort p := by cases T <;> cases h; rfl
    rw [i.fixed p eq]; rfl
  · rcases i.status with ⟨_, x⟩ | ⟨_, rfl⟩
    · exact .inl ⟨_, .wk x z⟩
    · exact .inr ⟨_, rfl⟩

theorem Represents.weaken (i : Represents P Γ m T) :
    Represents P (A :: Γ) (sh m) (sh T) := by
  intro w Δ d
  cases d with
  | cons d _ y _ =>
    obtain ⟨_, _, _, _, h, x⟩ := i d
    exact ⟨_, _, _, _, h, x.weaken (d.shift h y)⟩

theorem variableCase (r : Rules P e) (test : ClosedSpecializes P e) (x : D P Γ A (sort s)) :
    Represents P (A :: Γ) (var 0) (sh A) := by
  intro w Δ d
  cases d with
  | @cons _ Δ _ X t g n y a =>
    have z : Model w (X :: Δ) (sh A) t (sh X) := by
      refine ⟨.wk y y, n.ren _, ?_⟩
      unfold sh; rw [lifted, sub_ren_succ]; exact a.ren _
    exact completeImage r test (.cons g n y a) (t := s) (.wk x x) z (.start y) .var .refl

theorem lambdaCase (r : Rules P e) (test : ClosedSpecializes P e) (d : Locals w Γ Δ)
    (x : Model w Δ A s X) (y : Model w (X :: Δ) B t Y)
    (g : P.rule s t o) (j : D P (A :: Γ) B (sort t))
    (i : Represents P (A :: Γ) b B) : Result w Δ (lam A b) (pi A B) := by
  obtain ⟨v, ρ, F, h, z⟩ := i.castTo r test (d.more x) y j (.red .refl)
  have a := x.shift d h
  have l := y.shift (d.more x) h
  rw [move] at l z
  have p := a.product l g
  refine ⟨_, _, _, _, h, .abs z.typed p.typed, .lam a.nf z.nf, p.nf,
    .lam a.red z.red, p.red, ?_, .inl ⟨_, p.typed⟩⟩
  intro q h; cases h

theorem conversionCase (r : Rules P e) (test : ClosedSpecializes P e) (d : Locals w Γ Δ)
    (x : Model w Δ A s X) (j : D P Γ A (sort s)) (i : Represents P Γ m T)
    (c : Conv T A) : Result w Δ m A := by
  obtain ⟨_, _, _, h, z⟩ := i.castTo r test d x j c
  exact Result.before h (completeImage r test (d.moveTo h) j (x.shift d h)
    z.typed z.nf z.red)

end FrontierResearch.NormalTelescope
