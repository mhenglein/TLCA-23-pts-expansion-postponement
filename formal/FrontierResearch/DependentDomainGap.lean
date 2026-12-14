import FrontierResearch.DependentDomainLookup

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

/-- All possible assignments of the supplied value are tested, and
    all reducts of each one. Even a single accessible endpoint suffices. -/
def Apart (P : Spec S) (Γ : List (Tm S)) (a T : Tm S) :=
  ∀ {Y}, R P Γ a Y → Conv Y T → ∀ {V}, Red Y V →
    ¬ Walk (endpoints P Γ) T V ∧ ¬ endpoints P Γ V ∧ (Barrier V ∨ Shortage P Γ V)

theorem apart (n : ¬ Fit P Γ a T) : Apart P Γ a T := by
  intro Y x c V r
  have u := (Conv.red r).symm.trans c
  have h : ¬ endpoints P Γ V := fun v => n (ofEndpoint (.reduce rfl x r) u v)
  refine ⟨fun q => n ⟨_, q, .reduce rfl x r⟩, h, ?_⟩
  refine Classical.or_iff_not_imp_left.mpr fun b => Classical.byContradiction fun t => ?_
  obtain ⟨_, d, e⟩ := Clear.ready (P := P) (Γ := Γ) (X := V) ⟨b, t⟩
  exact n (ofEndpoint (.reduce rfl x (r.trans d)) ((Conv.red d).symm.trans u) e)

theorem literalFit (x : R P Γ a (sort s)) (c : Conv (sort s) T) : Fit P Γ a T :=
  ⟨_, .one (.literal (NF.sort.down c.symm)), x⟩

theorem neutralFit (x : R P Γ a U) (y : R P Γ U (sort p)) (c : Conv U T) (v : NoPi U) :
    Fit P Γ a T := by
  by_cases w : ∃ s, Red U (sort s)
  · obtain ⟨_, d⟩ := w
    exact literalFit (.reduce rfl x d) ((Conv.red d).symm.trans c)
  · exact ofEndpoint x c (add (.typ (.inert v (fun r => w ⟨_, r⟩)) (.inl v) y))

def Gap (P : Spec S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) :=
  ∃ i T, Lookup Z i T ∧ (∃ s, R P Γ (dev (T.sub σ)) (sort s)) ∧
    (¬ Fit P Γ (σ i) (dev (T.sub σ))) ∧
    ∀ {j U}, Lookup Z j U → i < j → Fit P Γ (σ j) (dev (U.sub σ))

theorem gap (z : Tel P Z) (d : Supply P Z Γ σ) (h : ¬ Covered P Z Γ σ) :
    Gap P Z Γ σ := by
  induction z generalizing σ with
  | nil => exact (h (fun l => by cases l)).elim
  | @cons Z A s t n x j =>
    by_cases older : Covered P Z Γ (tail σ)
    · have a := keptSort t d.older older x n
      have no : ¬ Fit P Γ (σ 0) (dev (A.sub (tail σ))) := by
        intro u
        apply h
        intro i T l
        cases l with
        | zero => rw [sub_ren]; exact u
        | succ l => rw [sub_ren]; exact older l
      refine ⟨0, _, .zero, ?_, ?_, ?_⟩
      · rw [sub_ren]; exact ⟨_, a⟩
      · rw [sub_ren]; exact no
      · intro i T l k
        cases l with
        | zero => cases k
        | succ l => rw [sub_ren]; exact older l
    · obtain ⟨i, T, l, u, w, r⟩ := j d.older older
      refine ⟨i+1, _, .succ l, ?_, ?_, ?_⟩
      · rw [sub_ren]; exact u
      · rw [sub_ren]; exact w
      · intro k Y m b
        cases m with
        | zero => cases b
        | succ g => rw [sub_ren]; exact r g (Nat.lt_of_succ_lt_succ b)

theorem Gap.notCovered (h : Gap P Z Γ σ) : ¬ Covered P Z Γ σ := by
  obtain ⟨_, _, l, _, n, _⟩ := h
  exact fun d => n (d l)

theorem Gap.both (h : Gap P Z Γ σ) (d : Blocks P Z Γ σ) :
    ∃ i T U p s, Lookup Z i T ∧ R P Γ (dev (T.sub σ)) (sort s) ∧
      (∀ {j A}, Lookup Z j A → i < j → Fit P Γ (σ j) (dev (A.sub σ))) ∧
      R P Γ (σ i) U ∧ R P Γ U (sort p) ∧ Conv U (dev (T.sub σ)) ∧
      (∃ A B, Red U (pi A B)) ∧
      ((σ i = var i ∧ Lookup Γ i U) ∨
        ∃ A b B, σ i = lam A b ∧ U = pi A B ∧ NF A ∧ R P (A :: Γ) b B) ∧
      Apart P Γ (σ i) (dev (T.sub σ)) ∧
      (Barrier (dev (T.sub σ)) ∨ Shortage P Γ (dev (T.sub σ))) := by
  obtain ⟨i, T, l, ⟨_, t⟩, n, o⟩ := h
  have k : Red (T.sub σ) (dev (T.sub σ)) := (Par.id _).triangle.red
  rcases source d l with ⟨_, v, c⟩ | ⟨_, _, x, y, c, r⟩
  · exact (n (literalFit v (c.trans (.red k)))).elim
  have b := c.trans (.red k)
  refine ⟨_, _, _, _, _, l, t, o, x, y, b, ?_, r, apart n, fault x b n⟩
  exact Classical.byContradiction fun g => n (neutralFit x y b (fun r => g ⟨_, _, r⟩))


end FrontierResearch.DependentDomain
