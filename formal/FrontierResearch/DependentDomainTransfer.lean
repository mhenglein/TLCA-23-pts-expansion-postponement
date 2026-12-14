import FrontierResearch.DependentDomainAction

namespace FrontierResearch.DependentDomain
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open LambdaInput (Cofinal)
open NormalTelescope (prod feed skip dummy system)
open NormalReturn (arr)
open SupplyReturn (Raised Suffix Right layer LayerMap)
open SortWitness (NoPi NoSort)
variable {F G : Tm S → Prop} {o h : Nat}

variable {w : Bool}

def Output (P : Spec S) (F : Tm S → Prop) (Γ : List (Tm S)) (m T : Tm S) :=
  ∃ U, Walk F T U ∧ R P Γ m U

theorem resultSort (x : Output P F Γ m (act w σ (sort s))) : R P Γ m (sort s) := by
  rw [actSort] at x
  obtain ⟨_, u, y⟩ := x
  exact .reduce rfl y (NF.sort.down u.conv.symm)

theorem transfer (x : R P Z m T) (d : Images P w F Z Γ σ) :
    Output P F Γ (act w σ m) (act w σ T) := by
  induction x generalizing F Γ σ with
  | ax l =>
    rw [actSort, actSort]
    exact ⟨_, .refl, d.valid.sorts l⟩
  | start =>
    have e : act w σ (var 0) = σ 0 := by cases w <;> rfl
    rw [e]
    exact d.get .zero
  | wk _ _ i _ => rw [actTail, actTail]; exact i d.older
  | prod _ _ r i j =>
    have u := resultSort (i d)
    rw [actPi, actSort]
    exact ⟨_, .refl, .prod u (resultSort (j (d.up u))) r⟩
  | abs _ _ i j =>
    have u := resultSort (j d)
    rw [actPi] at u
    obtain ⟨_, _, y, b, rule⟩ := Pair.form u
    obtain ⟨_, r, t⟩ := i (d.up y)
    rw [actLam, actPi]
    exact ⟨_, r.cod _, .abs t (.prod y (r.sorted (d.up y).good b) rule)⟩
  | @app _ f a A B _ _ i j =>
    obtain ⟨_, l, y⟩ := i d
    rw [actPi] at l
    obtain ⟨_, r, t⟩ := j d
    obtain ⟨_, g, b⟩ := l.apply d.good y t r.conv.symm
    obtain ⟨_, e, u⟩ := g.project d.good (actPlug w σ B a)
    exact ⟨_, e, .reduce rfl (actApp d.nf b) u⟩
  | reduce _ _ r i =>
    obtain ⟨_, l, y⟩ := i d
    obtain ⟨_, g, t⟩ := l.project d.good (actRed w σ r)
    exact ⟨_, g, .reduce rfl y t⟩
  | conv bad => cases bad


theorem raw (x : R P Z m T) (d : Images P false F Z Γ σ) :
    Output P F Γ (m.sub σ) (T.sub σ) := transfer x d

theorem developed (x : R P Z m T) (d : Images P true F Z Γ σ) :
    Output P F Γ (layer σ m) (layer σ T) := transfer x d

theorem replace (w : RangeOk P Γ F) (u : Walk F A X)
    (x : R P Γ a X) (y : R P (A :: Γ) b B) :
    Output P F Γ (b.inst a) (B.inst a) := by
  apply raw y
  refine ⟨valid x, (by intro e; cases e), w, ?_⟩
  intro i T l
  rw [act, ← inst]
  cases l with
  | zero => rw [inst_ren_succ]; exact ⟨_, u, x⟩
  | succ g => rw [inst_ren_succ]; exact ⟨_, .refl, (valid x).vars g⟩

theorem move (w : RangeOk P Γ F) (u : Walk F A X)
    (x : R P Γ X (sort s)) (y : R P (A :: Γ) b B) :
    Output P (Raised F) (X :: Γ) b B := by
  have d : Images P false (Raised F) (A :: Γ) (X :: Γ) var := by
    refine ⟨(valid x).extend x, (by intro e; cases e), RangeOk.up w x, ?_⟩
    intro i T l
    rw [act, sub_id]
    cases l with
    | zero => exact ⟨_, u.up, .start x⟩
    | succ g => exact ⟨_, .refl, .wk ((valid x).vars g) x⟩
  have k := raw y d
  rwa [sub_id, sub_id] at k

theorem Output.finish (x : Output P F Γ m T) : ∃ V, Red T V ∧ R P Γ m V := by
  obtain ⟨_, p, y⟩ := x
  obtain ⟨_, u, v⟩ := p.conv.join
  exact ⟨_, u, .reduce rfl y v⟩


end FrontierResearch.DependentDomain
