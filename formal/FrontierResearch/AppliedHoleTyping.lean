import FrontierResearch.AppliedHoleLink

namespace FrontierResearch.AppliedHole
open Tm Regular
open Uniqueness (view unique)
open ContextStep (sh)
open Loop (Term s)
open Delay (P)
variable {Γ Δ Z : List Term} {A B X T U V f g b c a d m n t r p q u v : Term} {ρ : Nat → Nat}
  {i j k l : Nat} {F : Term → Prop}

variable {o : Term}

def Carries (Γ : List Term) (m T : Term) :=
  ∀ {Z Δ ρ F o n U}, Link Γ Z Δ ρ F o → Trim F o (m.ren ρ) n → D P Δ n U →
    ∃ V, Trim F o (T.ren ρ) V ∧ R P Δ n V

theorem Carries.sort (f : Carries Γ m s) (l : Link Γ Z Δ ρ F o)
    (v : Trim F o (m.ren ρ) n) (d : D P Δ n s) : R P Δ n s := by
  obtain ⟨_, e, k⟩ := f l v d
  exact (ProductHead.someSort k d).choose_spec

theorem Carries.wk (f : Carries Γ m T) : Carries (A :: Γ) (sh m) (sh T) := by
  intro Z Δ ρ F o n U l v d
  unfold sh at v ⊢
  rw [ren_ren] at v ⊢
  exact f l.drop v d

def Domain (Γ : List Term) (m : Term) :=
  ∀ {A B}, m = pi A B → Carries Γ A s

theorem Domain.wk (h : Domain Γ m) : Domain (X :: Γ) (sh m) := by
  intro A B e
  cases m with
  | pi => cases e; exact Carries.wk (h rfl)
  | _ => cases e

theorem appCase (old : R P Γ (app f a) (B.inst a)) (p : Carries Γ f (pi A B)) (q : Carries Γ a A) :
    Carries Γ (app f a) (B.inst a) := by
  intro Z Δ ρ F o n U l v d
  rw [ren] at v
  cases v with
  | cut => exact ⟨_, .cut, l.valid.sorts trivial⟩
  | point => exact ⟨_, .cut, l.point⟩
  | tree => exact ⟨_, .cut, arrowSorted l.valid⟩
  | wrap w => exact ⟨_, .tree, l.wrap (m := app f a) w old⟩
  | app t b =>
    cases view d with
    | app g x =>
      obtain ⟨_, k, y⟩ := p l t g
      obtain ⟨_, _, z⟩ := q l b x
      have j := unique Reflection.oneSort.1 (Subject.sound y) g
      rw [ren] at k
      cases k with
      | cut =>
        obtain ⟨_, w, e⟩ := j.join
        obtain ⟨_, _, rfl, _⟩ := e.pi_inv
        cases w.fromSort
      | point => exact (SortWitness.transferPi l.terminal j .refl).elim
      | wrap w => exact (noTree (l.typed w)).elim
      | tree =>
        have u := unique Reflection.oneSort.1 (Subject.sound z) x
        exact ⟨_, .cut, NormalTelescope.applyConv (B := s) y z
          (u.trans (Uniqueness.piParts j).1.symm)⟩
      | pi _ r =>
        have u := unique Reflection.oneSort.1 (Subject.sound z) x
        rw [ren_inst]
        exact ⟨_, r.inst b, NormalTelescope.applyConv y z (u.trans (Uniqueness.piParts j).1.symm)⟩

theorem lamCase (old : R P Γ (lam A b) (pi A B)) (a₀ : R P Γ A s)
    (p : Carries (A :: Γ) b B) (q : Carries Γ (pi A B) s)
    (h : Domain Γ (pi A B)) : Carries Γ (lam A b) (pi A B) := by
  intro Z Δ ρ F o n U l v d
  rw [ren] at v
  cases v with
  | cut => exact ⟨_, .cut, l.valid.sorts trivial⟩
  | point => exact ⟨_, .cut, l.point⟩
  | tree => exact ⟨_, .cut, arrowSorted l.valid⟩
  | wrap w => exact ⟨_, .tree, l.wrap (m := lam A b) w old⟩
  | lam x c =>
    cases view d with
    | abs y z =>
      obtain ⟨_, a⟩ := domain z
      have w := Carries.sort (h rfl) l x a
      obtain ⟨_, k, t⟩ := p (l.up a₀ w x) c y
      have j := sorted (Subject.sound t)
      exact ⟨_, .pi x k, .abs t (q.sort l (.pi x k) (.prod (u := ()) a j trivial))⟩

theorem carry (x : R P Γ m T) : Carries Γ m T ∧ Domain Γ m := by
  induction x with
  | ax =>
    refine ⟨?_, fun e => by cases e⟩
    intro Z Δ ρ F o n U l v d
    cases v with
    | cut => exact ⟨_, .cut, l.valid.sorts trivial⟩
    | point => exact ⟨_, .cut, l.point⟩
    | tree => exact ⟨_, .cut, arrowSorted l.valid⟩
    | wrap w => exact (noFun (l.typed w)).elim
  | start g =>
    refine ⟨?_, fun e => by cases e⟩
    intro Z Δ ρ F o n U l v d
    cases v with
    | cut => exact ⟨_, .cut, l.valid.sorts trivial⟩
    | point => exact ⟨_, .cut, l.point⟩
    | tree => exact ⟨_, .cut, arrowSorted l.valid⟩
    | wrap w => exact ⟨_, .tree, l.wrap w (.start g)⟩
    | var => exact l.vars .zero
  | wk _ _ i _ => exact ⟨Carries.wk i.1, Domain.wk i.2⟩
  | prod g _ _ i j =>
    refine ⟨?_, fun e => by cases e; exact i.1⟩
    intro Z Δ ρ F o n U l v d
    rw [ren] at v
    cases v with
    | cut => exact ⟨_, .cut, l.valid.sorts trivial⟩
    | point => exact ⟨_, .cut, l.point⟩
    | tree => exact ⟨_, .cut, arrowSorted l.valid⟩
    | wrap w => exact (noTree (l.typed w)).elim
    | pi x y =>
      cases view d with
      | prod a b =>
        have r := Carries.sort i.1 l x a
        exact ⟨_, .cut, .prod r (Carries.sort j.1 (l.up g r x) y b) trivial⟩
  | abs y t i j =>
    obtain ⟨_, x⟩ := domain t
    exact ⟨lamCase (.abs y t) x i.1 j.1 j.2, fun e => by cases e⟩
  | app y t i j => exact ⟨appCase (.app y t) i.1 j.1, fun e => by cases e⟩
  | conv e => cases e
  | reduce _ _ r i =>
    refine ⟨?_, i.2⟩
    intro Z Δ ρ F o n U l v d
    obtain ⟨_, k, t⟩ := i.1 l v d
    obtain ⟨_, p, q⟩ := k.project l.closed (Subject.sound l.point) (r.ren ρ) (sorted (Subject.sound t))
    exact ⟨_, q, .reduce rfl t p⟩

theorem transfer (p : SortWitness.NoPi o) (r : R P Γ o s) (x : R P Γ m T)
    (h : Trim (good Γ) o m n) (d : D P Γ n U) :
    ∃ V, Trim (good Γ) o T V ∧ R P Γ n V := by
  have w := (carry x).1 (Link.same (valid x) r p) (n := n) (U := U)
  rw [Spines.renId, Spines.renId] at w
  exact w h d

end FrontierResearch.AppliedHole
