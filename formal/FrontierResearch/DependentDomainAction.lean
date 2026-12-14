import FrontierResearch.DependentDomainWalk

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

open SupplyReturn (layerShift layerTail layerPlug layerMono liftNF contractDirect)
variable {w : Bool}

/-- In the raw case even the images may be nonnormal. In the other
    case contract just the calls arising directly at a variable. -/
def act : Bool → (Nat → Tm S) → Tm S → Tm S
  | false, σ, m => m.sub σ
  | true, σ, m => layer σ m

theorem actSort (w : Bool) (σ : Nat → Tm S) (s : S) :
    act w σ (sort s) = sort s := by cases w <;> rfl

theorem actPi (w : Bool) (σ : Nat → Tm S) (A B : Tm S) :
    act w σ (pi A B) = pi (act w σ A) (act w (lift σ) B) := by cases w <;> rfl

theorem actLam (w : Bool) (σ : Nat → Tm S) (A b : Tm S) :
    act w σ (lam A b) = lam (act w σ A) (act w (lift σ) b) := by cases w <;> rfl

theorem actUp (w : Bool) (σ : Nat → Tm S) (T : Tm S) :
    act w (lift σ) (sh T) = sh (act w σ T) := by
  cases w
  · exact sub_ren_succ _ _
  · exact (layerShift _ _).symm

theorem actTail (w : Bool) (σ : Nat → Tm S) (T : Tm S) :
    act w σ (T.ren Nat.succ) = act w (tail σ) T := by
  cases w
  · exact sub_ren _ _ _
  · exact layerTail _ _

theorem actRed (w : Bool) (σ : Nat → Tm S) (r : Red T U) :
    Red (act w σ T) (act w σ U) := by
  cases w
  · exact r.sub _
  · exact layerMono _ r

theorem actPlug (w : Bool) (σ : Nat → Tm S) (B a : Tm S) :
    Red ((act w (lift σ) B).inst (act w σ a)) (act w σ (B.inst a)) := by
  cases w
  · simp only [act, sub_inst]; exact .refl
  · exact layerPlug _ _ _

theorem actApp (n : w = true → ∀ i, NF (σ i))
    (x : R P Γ (app (act w σ f) (act w σ a)) T) : R P Γ (act w σ (app f a)) T := by
  cases w
  · exact x
  · exact contractDirect (n rfl) x

structure Images (P : Spec S) (w : Bool) (F : Tm S → Prop)
    (Z Γ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  valid : Valid P .only Γ
  nf : w = true → ∀ i, NF (σ i)
  good : RangeOk P Γ F
  get : ∀ {i T}, Lookup Z i T → ∃ U, Walk F (act w σ T) U ∧ R P Γ (σ i) U

theorem Images.up (d : Images P w F Z Γ σ) (x : R P Γ (act w σ A) (sort s)) :
    Images P w (Raised F) (A :: Z) (act w σ A :: Γ) (lift σ) where
  valid := d.valid.extend x
  nf y := liftNF (d.nf y)
  good := RangeOk.up d.good x
  get l := by
    cases l with
    | zero =>
      rw [actUp]
      exact ⟨_, .refl, .start x⟩
    | succ g =>
      obtain ⟨_, u, k⟩ := d.get g
      rw [actUp]
      exact ⟨_, u.up, .wk k x⟩

theorem Images.older (d : Images P w F (A :: Z) Γ σ) :
    Images P w F Z Γ (tail σ) where
  valid := d.valid
  nf y i := d.nf y (i+1)
  good := d.good
  get l := by have x := d.get (.succ l); rwa [actTail] at x


end FrontierResearch.DependentDomain
