import BelowNormal
import FrontierResearch.DomainDescentClosed

namespace FrontierResearch.BelowDomain
open Tm Regular Uniqueness SortPaths DomainLists
open ExtraArgument.Fixed (NF)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m n f a A B C T U V W X Y : Tm S} {p q s t i j : S} {k : Nat}
open DomainDescent (Good Cover stable fits)
open ResidualCall (Answer Fits SupplyMap supply)
variable {Ξ : List (Tm S)} {σ τ : Nat → Tm S}

/-- Ordinary substitution for moving Fits. Its other component
    transports R derivations with an answer on each assigned type. -/
structure Map (P : Spec S) (Γ Δ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  ord : MapTo P .ordinary Γ Δ σ
  answers : SupplyMap P Γ Δ σ

theorem Map.id (r : R P Γ m T) : Map P Γ Γ var := by
  refine ⟨ResidualCall.reflMap (valid (Subject.sound r)), valid r, ?_⟩
  intro i A l
  rw [sub_id]
  exact ⟨_, .same, (valid r).vars l⟩

theorem Map.up (e : Map P Γ Δ σ) (x : R P Δ (A.sub σ) (sort s)) :
    Map P (A :: Γ) (A.sub σ :: Δ) (lift σ) :=
  ⟨extend e.ord (Subject.sound x), e.answers.up x⟩

theorem Map.comp (u : Map P Γ Δ σ) (v : Map P Δ Ξ τ) :
    Map P Γ Ξ (fun i => (σ i).sub τ) := by
  refine ⟨⟨v.ord.valid, ?_⟩, v.answers.valid, ?_⟩
  · intro i A l
    rw [← sub_sub]
    exact transport (u.ord.vars l) v.ord
  · intro i A l
    rw [← sub_sub]
    obtain ⟨_, t, y⟩ := u.answers.get l
    obtain ⟨_, h, z⟩ := supply y v.answers
    exact ⟨_, (t.move v.ord).trans h, z⟩

theorem Map.singleArg (g : Good P A) (x : R P Γ A (sort s)) (r : R P Γ a V)
    (c : Conv A V) : Map P (A :: Γ) Γ (single a) := by
  have d := Subject.sound x
  refine ⟨Barrier.one (.conv rfl (Subject.sound r) d c.symm), valid r, ?_⟩
  intro i T h
  rw [← inst]
  cases h with
  | zero => rw [inst_ren_succ]; exact ⟨_, fits g d c, r⟩
  | succ l => rw [inst_ren_succ]; exact ⟨_, .same, (valid r).vars l⟩

/-- The new binder may be at a later domain and another sort.
    Fits permits an answer at the unreduced declaration. -/
theorem Map.under (e : Map P Γ Δ σ) (g : Good P (A.sub σ)) (x : R P Γ A (sort s))
    (r : Red (A.sub σ) X) (z : R P Δ X (sort t)) :
    Map P (A :: Γ) (X :: Δ) (lift σ) := by
  have d := transport (Subject.sound x) e.ord
  have w := Subject.sound z
  refine ⟨⟨(valid w).extend w, ?_⟩, (valid z).extend z, ?_⟩
  · intro i T l
    cases l with
    | zero =>
      rw [sub_ren_succ]
      exact .conv rfl (.start w) (.wk d w) (.symm (.red (r.ren _)))
    | succ h =>
      rw [sub_ren_succ]
      exact .wk (e.ord.vars h) w
  · intro i T l
    cases l with
    | zero =>
      rw [sub_ren_succ]
      exact ⟨_, (fits g d (.red r)).wk z, .start z⟩
    | succ h =>
      obtain ⟨_, k, y⟩ := e.answers.get h
      rw [sub_ren_succ]
      exact ⟨_, k.wk z, .wk y z⟩

end FrontierResearch.BelowDomain
