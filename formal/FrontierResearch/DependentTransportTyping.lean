import FrontierResearch.DependentTransportPath

namespace FrontierResearch.DependentTransport
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open SupplyReturn (layer layerDev layerPlug layerMono Reaches Allowed)

open SupplyReturn (layerShift layerTail liftNF contractDirect direct)
variable {F : List (Tm S) → Tm S → Tm S → Prop}

theorem directStep (σ : Nat → Tm S) (f a : Tm S) :
    let g := layer σ f
    let m := NormalReturn.call (direct f) g a
    m = app g a ∨ ∃ L b, g = lam L b ∧ m = inst b a := by
  dsimp only
  cases direct f <;> cases layer σ f <;> first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩

theorem Carry.call (h : Carry P Ξ F Γ (layer σ f) (pi A B)) (v : Matchable P Γ a A)
    (n : ∀ i, NF (σ i)) :
    Carry P Ξ F Γ (NormalReturn.call (direct f) (layer σ f) a) (B.inst a) := by
  by_cases u : R P Γ (NormalReturn.call (direct f) (layer σ f) a) (B.inst a)
  · exact .inl u
  rcases h with y | p
  · obtain ⟨_, g, c⟩ := v
    exact (u (contractDirect n (NormalTelescope.applyConv y g c))).elim
  · obtain ⟨_, x, c⟩ := p.matchable.call v
    exact .inr (.call p v (directStep _ _ _) ⟨_, contractDirect n x, c⟩ u)

structure Env (P : Spec S) (F : List (Tm S) → Tm S → Tm S → Prop)
    (Z Γ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  valid : Valid P .only Γ
  nf : ∀ i, NF (σ i)
  vars : ∀ {i T}, Lookup Z i T → Matchable P Γ (σ i) (layer σ T) ∧
    (R P Γ (σ i) (layer σ T) ∨ F Γ (σ i) (layer σ T))

def Lifts (P : Spec S) (F : List (Tm S) → Tm S → Tm S → Prop) :=
  ∀ {Γ m T A s}, F Γ m T → R P Γ A (sort s) → F (A :: Γ) (sh m) (sh T)

theorem Env.extend (d : Env P F Z Γ σ) (l : Lifts P F) (x : R P Γ (layer σ A) (sort s)) :
    Env P F (A :: Z) (layer σ A :: Γ) (lift σ) where
  valid := d.valid.extend x
  nf := liftNF d.nf
  vars h := by
    cases h with
    | zero => rw [← layerShift]; exact ⟨.exact (.start x), .inl (.start x)⟩
    | succ h =>
      rw [← layerShift]
      obtain ⟨y, w⟩ := d.vars h
      exact ⟨y.up x, w.imp (fun z => .wk z x) (fun z => l z x)⟩

theorem Env.tail (d : Env P F (A :: Z) Γ σ) : Env P F Z Γ (NormalTelescope.tail σ) where
  valid := d.valid
  nf i := d.nf (i+1)
  vars h := by have x := d.vars (.succ h); rwa [layerTail] at x

/-- Work on the R proof itself. This includes pre-existing redexes
    in its product formation premises. -/
theorem follow (x : R P Z m T) (d : Env P F Z Γ σ) (l : Lifts P F)
    (a : ∃ Δ, Γ = Δ ++ Ξ) (u : ¬ Blocked P Ξ F) :
    Carry P Ξ F Γ (layer σ m) (layer σ T) := by
  have step {Δ : List (Tm S)} (b : ∃ U, Δ = U ++ Ξ) (A : Tm S) : ∃ U, A :: Δ = U ++ Ξ := by
    obtain ⟨U, rfl⟩ := b
    exact ⟨A :: U, rfl⟩
  induction x generalizing Γ σ with
  | ax g => exact .inl (d.valid.sorts g)
  | start =>
    obtain ⟨y, v⟩ := d.vars .zero
    apply Classical.or_iff_not_imp_left.mpr
    exact fun n => .start (v.resolve_left n) y n
  | wk _ _ j _ => rw [layerTail, layerTail]; exact j d.tail a
  | prod _ _ g j k =>
    have w := (j d a).matchable.normal .sort
    exact .inl (.prod w ((k (d.extend l w) (step a _)).matchable.normal .sort) g)
  | @abs _ A _ B _ _ _ j k =>
    have w : R P Γ (pi (layer σ A) (layer (lift σ) B)) _ := (k d a).matchable.normal .sort
    obtain ⟨_, g⟩ := domain w
    exact (j (d.extend l g) (step a _)).wrap w a u
  | @app _ f v A B _ _ j k =>
    exact ((j d a).call (k d a).matchable d.nf).project (layerPlug σ B v)
  | reduce _ _ r j => exact (j d a).project (layerMono σ r)
  | conv bad => cases bad


end FrontierResearch.DependentTransport
