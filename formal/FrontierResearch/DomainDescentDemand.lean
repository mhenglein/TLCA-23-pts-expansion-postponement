import FrontierResearch.DomainDescentRigid

namespace FrontierResearch.DomainDescent
open Tm Regular
open NormalTelescope (Rules feed)
open ActualIdentity (ident Crossing)
open ResidualCall (Source Block Fits)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p s t o : S} {A C X Y T U V : Tm S}
  {u v a b c d g h m n r w x y z : Tm S} {i j k l : Nat} {H : Source S}

/-- A literal loss along a spine of the given inhabitant. -/
def Request (P : Spec S) (H : Source S) (Γ : List (Tm S)) (A a : Tm S) :=
  ∃ Δ X Y c p, Route P Γ A a Δ X c ∧ D P Δ c X ∧ R P Δ X (sort p) ∧
    ¬ R P Δ Y (sort p) ∧ Head P H Δ X Y

theorem demand (b : Block P Γ A U) (r : Red U V) (h : Head P H Γ A V)
    (x : D P Γ A (sort s)) (y : D P Γ a A) : Request P H Γ A a := by
  induction b generalizing V s a with
  | move j _ i =>
    obtain ⟨_, _, _, _, _, k, g⟩ := i (r.sub _) (h.sub x j) (transport x j) (transport y j)
    exact ⟨_, _, _, _, _, .move j k, g⟩
  | cut t z i =>
    rcases h.project x t with o | ⟨_, u, l⟩
    · exact ((Fits.same.expand (r.trans o)).win z).elim
    have d := Subject.reduction x t
    obtain ⟨_, _, _, _, _, k, g⟩ := i (r.trans u) l d (.conv rfl y d (.red t))
    exact ⟨_, _, _, _, _, .cut t k, g⟩
  | @test Γ T U p l _ i =>
    by_cases g : R P Γ V (sort p)
    · exact i _ r g .refl h x y
    · exact ⟨_, _, _, _, _, .done, y, l, g, h⟩
  | feed u t _ i =>
    obtain ⟨_, l⟩ := domain x
    obtain ⟨_, k⟩ := codomain x
    have w := Has.conv rfl u l t
    cases h with
    | right g =>
      obtain ⟨_, _, _, _, _, z, m⟩ := i _ _ r .refl (g.sub k (Barrier.one w))
        (instantiate k w) (.app y w)
      exact ⟨_, _, _, _, _, .feed w z, m⟩

theorem Request.directCall (u : Request P H Γ A a) : Direct P H := by
  obtain ⟨_, _, _, _, _, _, _, x, n, h⟩ := u
  exact direct h x fun k => n (Repair.exactSort k)

theorem blocked (v : Crossing P e Y C X V) : Block P [] X V := by
  apply Classical.byContradiction
  intro h
  have k : Fits P [] X V := ⟨.red v.step.one.red, h⟩
  obtain ⟨_, j⟩ := v.rest
  have d := j.first
  have m : ResidualCall.SupplyMap P [X] [V] var := by
    refine ⟨(valid d).extend d, ?_⟩
    intro i A g
    rw [sub_id]
    cases g with
    | zero => exact ⟨_, k.wk d, .start d⟩
    | succ l => cases l
  have p : R P [V] C (sort e) := by
    have t := (ResidualCall.supply v.body m).sort
    rwa [sub_id] at t
  exact v.under .refl _ p

theorem ask (r : Rules P e) (v : Crossing P e Y C X V) (h : Head P H [] X V) :
    Request P H [] X (ident Y) := by
  have y := Subject.sound (ActualIdentity.identity r v.domain)
  obtain ⟨_, j⟩ := v.rest
  have t := Subject.sound v.first
  exact demand (blocked v) .refl h t
    (.conv rfl y t (.symm (.red (v.step.one.red.trans j.red))))

end FrontierResearch.DomainDescent
