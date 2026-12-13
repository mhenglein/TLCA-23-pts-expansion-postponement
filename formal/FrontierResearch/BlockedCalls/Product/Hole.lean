import FrontierResearch.BlockedCalls.Product.Boundary

namespace FrontierResearch.BlockedCalls.Product
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
open WrappedCalls.Projection WrappedCalls.Descent
open FrontierResearch.Loop (Term s arr)
open Delay (P)
open WrappedCalls.Checks (base)
variable {m n f g a b L X Y A B T U V Z : Term} {Γ : List Term}
  {σ τ : Nat → Term} {i : Nat}

private def Gap (σ τ : Nat → Term) (ρ : Nat → Nat) (i : Nat) :=
  σ i = waitGen ∧ τ i = gen ∧ (∀ j, σ (ρ j) = var j) ∧ (∀ j, τ (ρ j) = var j)

private theorem upGap {ρ} (e : Gap σ τ ρ i) :
    Gap (lift σ) (lift τ) (under ρ) (i+1) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [lift,e.1,ren_as_sub,TypeEquation.closed waitTyped _]
  · rw [lift,e.2.1,ren_as_sub,TypeEquation.closed genTyped _]
  · rintro (_|j)
    · rfl
    rw [under,lift,e.2.2.1]
    rfl
  rintro (_|j)
  · rfl
  rw [under,lift,e.2.2.2]
  rfl

private theorem unchanged {ρ} (h : ∀ j, σ (ρ j) = var j) (m : Term) :
    (m.ren ρ).sub σ = m := by rw [sub_ren,funext h,sub_id]

private theorem openAt {ρ} (e : Gap σ τ ρ i) (q : Switch m n) :
    ∃ c : Term, c.sub σ = m ∧ c.sub τ = n := by
  induction q generalizing σ τ ρ i with
  | atGen => exact ⟨var i,e.1,e.2.1⟩
  | @left _ _ a _ ih =>
    obtain ⟨x,l,r⟩ := ih e
    exact ⟨app x (a.ren ρ),by rw [sub,l,unchanged e.2.2.1],by rw [sub,r,unchanged e.2.2.2]⟩
  | @right f _ _ _ ih =>
    obtain ⟨x,l,r⟩ := ih e
    exact ⟨app (f.ren ρ) x,by rw [sub,l,unchanged e.2.2.1],by rw [sub,r,unchanged e.2.2.2]⟩
  | @dom _ _ b _ ih =>
    obtain ⟨x,l,r⟩ := ih e
    have u := upGap e
    exact ⟨pi x (b.ren (under ρ)),by rw [sub,l,unchanged u.2.2.1],by rw [sub,r,unchanged u.2.2.2]⟩
  | @cod f _ _ _ ih =>
    obtain ⟨x,l,r⟩ := ih (upGap e)
    exact ⟨pi (f.ren ρ) x,by rw [sub,l,unchanged e.2.2.1],by rw [sub,r,unchanged e.2.2.2]⟩
  | @ann _ _ b _ ih =>
    obtain ⟨x,l,r⟩ := ih e
    have u := upGap e
    exact ⟨lam x (b.ren (under ρ)),by rw [sub,l,unchanged u.2.2.1],by rw [sub,r,unchanged u.2.2.2]⟩
  | @body f _ _ _ ih =>
    obtain ⟨x,l,r⟩ := ih (upGap e)
    exact ⟨lam (f.ren ρ) x,by rw [sub,l,unchanged e.2.2.1],by rw [sub,r,unchanged e.2.2.2]⟩

theorem Switch.opened (h : Switch m n) : ∃ c : Term, c.inst waitGen = m ∧ c.inst gen = n :=
  openAt (σ := single waitGen) (τ := single gen) (ρ := Nat.succ) (i := 0)
    ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩ h

theorem genInput : Input gen := by
  refine ⟨?_,by intro X e; cases e⟩
  intro X w
  simp only [gen,use,s,takes,family,self,arr,ren,ident,Report,or_false,false_or] at w
  rcases w with w|w|w|w <;> cases w with
  | direct p =>
    constructor
    rintro _ ⟨_,_,h,e⟩
    cases h <;> first | (rename_i t _; cases t) | simp [Report] at e
  | wrap p =>
    cases p <;> repeat' (rename_i z; cases z)

end FrontierResearch.BlockedCalls.Product
