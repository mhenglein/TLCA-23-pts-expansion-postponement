import FrontierResearch.FreshAppliedFormation

namespace FrontierResearch.FreshApplied
open Tm Regular
open Uniqueness (view)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z : List (Tm S)} {e p q r t : S}
  {A B T U V f g b c a d m n z w : Tm S} {ρ : Nat → Nat} {i j k l : Nat} {F : Tm S → Prop}

theorem appCase (old : R P Γ (app f a) (B.inst a)) (p : Carries P e Γ f (pi A B))
    (q : Carries P e Γ a A) : Carries P e Γ (app f a) (B.inst a) := by
  intro Z Δ ρ F n U l v d
  rw [ren] at v
  cases v with
  | cut => exact ⟨_, .cut, l.valid.sorts l.fresh.ax⟩
  | tree => exact ⟨_, .cut, arrowSorted l.fresh l.valid⟩
  | wrap w => exact ⟨_, .tree, l.wrap (m := app f a) w old⟩
  | app t b =>
    cases view d with
    | app g x =>
      obtain ⟨_, k, y⟩ := p l t g
      obtain ⟨_, j, z⟩ := q l b x
      rw [ren] at k
      cases k with
      | cut =>
        obtain ⟨_, _, r, _⟩ := SortPaths.commonDomain g (Subject.sound y)
        cases r.fromSort
      | wrap w => exact (noTree (l.typed w)).elim
      | tree =>
        have c := domains l.fresh .cut j.mask (Subject.sound y) (Subject.sound z) d
        exact ⟨_, .cut, NormalTelescope.applyConv (B := sort e) y z c⟩
      | pi h r =>
        have c := domains l.fresh h.mask j.mask (Subject.sound y) (Subject.sound z) d
        rw [ren_inst]
        exact ⟨_, r.inst b, NormalTelescope.applyConv y z c⟩

theorem lamCase (old : R P Γ (lam A b) (pi A B)) (g : R P Γ (pi A B) (sort p))
    (y : Carries P e (A :: Γ) b B)
    (h : Domain P e Γ (pi A B)) : Carries P e Γ (lam A b) (pi A B) := by
  intro Z Δ ρ F n U l v d
  rw [ren] at v
  cases v with
  | cut => exact ⟨_, .cut, l.valid.sorts l.fresh.ax⟩
  | tree => exact ⟨_, .cut, arrowSorted l.fresh l.valid⟩
  | wrap w => exact ⟨_, .tree, l.wrap (m := lam A b) w old⟩
  | lam x c =>
    cases view d with
    | abs body prod =>
      obtain ⟨_, da⟩ := domain prod
      obtain ⟨_, a⟩ := domain g
      obtain ⟨⟨_, w⟩, u⟩ := h l rfl x da
      obtain ⟨_, k, t⟩ := y (l.up a w x) c body
      obtain ⟨_, b₀⟩ := codomain g
      obtain ⟨_, j⟩ := typedAssignment l.fresh k b₀ t
      obtain ⟨_, m⟩ := u k j
      exact ⟨_, .pi x k, .abs t m⟩

theorem carry (w : Fresh P e) (d : R P Γ m T) : Carries P e Γ m T ∧ Domain P e Γ m := by
  induction d with
  | ax u =>
    refine ⟨?_, fun _ h => by cases h⟩
    intro Z Δ ρ F n U l v d
    cases v with
    | sort => exact ⟨_, .sort, l.valid.sorts u⟩
    | cut => exact ⟨_, .cut, l.valid.sorts w.ax⟩
    | tree => exact ⟨_, .cut, arrowSorted w l.valid⟩
    | wrap h => exact (noFun (l.typed h)).elim
  | start g =>
    refine ⟨?_, fun _ h => by cases h⟩
    intro Z Δ ρ F n U l v d
    cases v with
    | cut => exact ⟨_, .cut, l.valid.sorts w.ax⟩
    | tree => exact ⟨_, .cut, arrowSorted w l.valid⟩
    | wrap h => exact ⟨_, .tree, l.wrap h (.start g)⟩
    | var => exact l.vars .zero
  | wk _ _ i _ => exact ⟨Carries.wk i.1, Domain.wk i.2⟩
  | prod g _ rule i j =>
    refine ⟨?_, components g rule i.1 j.1⟩
    intro Z Δ ρ F n U l v d
    rw [ren] at v
    cases v with
    | cut => exact ⟨_, .cut, l.valid.sorts w.ax⟩
    | tree => exact ⟨_, .cut, arrowSorted w l.valid⟩
    | wrap h => exact (noTree (l.typed h)).elim
    | pi x y =>
      cases view d with
      | prod a b =>
        obtain ⟨_, k, c⟩ := Carries.form i.1 l x a
        have u := Carries.form j.1 (l.up g k x) y b
        obtain ⟨_, t, rfl | rfl⟩ := Form.product w ⟨_, k, c⟩ u rule
        · exact ⟨_, .sort, t⟩
        exact ⟨_, .cut, t⟩
  | abs y t i j => exact ⟨lamCase (.abs y t) t i.1 j.2, fun _ h => by cases h⟩
  | app y t i j => exact ⟨appCase (.app y t) i.1 j.1, fun _ h => by cases h⟩
  | conv h => cases h
  | reduce _ _ r i =>
    refine ⟨?_, i.2⟩
    intro Z Δ ρ F n U l v d
    obtain ⟨_, k, t⟩ := i.1 l v d
    obtain ⟨_, p, q⟩ := k.assigned l.closed (r.ren ρ) (Subject.sound t)
    exact ⟨_, q, .reduce rfl t p⟩

theorem transfer (w : Fresh P e) (x : R P Γ m T) (h : Trim e (good P e Γ) m n) (d : D P Γ n U) :
    ∃ V, Trim e (good P e Γ) T V ∧ R P Γ n V := by
  have u := (carry w x).1 (Link.same w (valid x)) (n := n) (U := U)
  rw [Spines.renId, Spines.renId] at u
  exact u h d

end FrontierResearch.FreshApplied
