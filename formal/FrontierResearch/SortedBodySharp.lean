import FrontierResearch.SortedBodyTest

namespace FrontierResearch.SortedBody
open Tm Regular ContextStep SortWitness
open HeadCall (Recover CanType)
open NeutralCase (Other Twice)
open NormalIdentity (checker)
open PairWitness (nodes)
open Universal (Ω)
universe u v
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e : S}
  {I J a b : Tm S}

theorem nonsort (h : Mismatch I J) : NoSort I := by
  intro p
  refine transferSort (m := J) ?_ (Conv.red h.step.red).symm
  intro s l
  obtain ⟨_,_,eq,_⟩ := h.2 _ l
  cases eq

/-- The earlier neutral clause suffices by itself, even though
    the original variables of a direct call can have product types. -/
theorem other (r : ContextInput.Rules P e) (o : Other P) : Test P e := by
  intro Γ I J h
  obtain ⟨i,d,y,l⟩ := premises r h
  exact NeutralCase.recover d y (.red l.step.red) (nonproduct l) (nonsort l)
    (o i y l.step.red (nonproduct l) (nonsort l))

theorem universalOther : (∀ (I : Type v) (H : Spec I), EP H) ↔ Other Ω :=
  ⟨fun h => (NeutralCase.necessary (HeadCall.fixed.mpr (HeadCall.universal.mp h))).2,
    fun o => universal.mpr (other ContextForce.rules o)⟩

theorem singleOther : EP Delay.P ↔ Other Delay.P :=
  ⟨fun h => (NeutralCase.necessary h).2,
    fun o => single.mpr (other ⟨trivial,fun _ => trivial⟩ o)⟩

private theorem pos (m : Tm S) : 0 < nodes m := by
  cases m <;> simp [nodes] <;> omega

/-- The bound on b needs no shape condition on I. The bound on
    every reduct of the argument assumes only absence of product reducts. -/
theorem lower (d : R P (I :: Γ) b (sort e)) (y : R P Γ a J) (l : Red I J)
    (h : ¬ Recover P Γ (b.inst a)) :
    5 ≤ nodes b ∧ (NoPi I → ∀ v, Red a v → 3 ≤ nodes v) := by
  refine ⟨Nat.le_of_not_lt (fun t => h ⟨_,.refl,_,smaller d y l t⟩),?_⟩
  intro n v j
  have w : NoSort I := by
    intro p k
    obtain ⟨_,i⟩ := ProductHead.previous d
    have z := BareResult.Bare.sort.restore (valid i) (Subject.reduction (Subject.sound i) k)
    obtain ⟨_,u,t⟩ := Conv.join ((Conv.red l).symm.trans (.red k))
    cases t.fromSort
    obtain ⟨_,_,g⟩ := NeutralSubst.substitute (transferPi n (.red k)) z (.red k) d
      (.reduce rfl y u)
    exact h ⟨_,.refl,_,g⟩
  have bad : ¬ Twice P Γ a := fun t => h (NeutralCase.recover d y (.red l) n w t)
  obtain ⟨f,x,rfl⟩ := (NeutralCase.trapped y (transferPi n (.red l))
    (transferSort w (.red l)) bad j).1
  have := pos f
  have := pos x
  simp only [nodes]
  omega

def Failure (P : Spec S) (e : S) :=
  ∃ Γ I J, Input P e Γ I J ∧
    ¬ Recover P (checker e I :: Γ) ((body e).inst (arg e))

theorem failure : ¬ Test P e ↔ Failure P e := by
  constructor
  · intro n
    apply Classical.byContradiction
    intro h
    apply n
    intro Γ I J d
    exact Classical.byContradiction (fun b => h ⟨Γ,I,J,d,b⟩)
  · rintro ⟨_,_,_,d,h⟩ t
    exact h (t d)

theorem universalFailure : ¬ (∀ (I : Type v) (H : Spec I), EP H) ↔ Failure Ω none :=
  (not_congr universal).trans failure

theorem singleFailure : ¬ EP Delay.P ↔ Failure Delay.P () :=
  (not_congr single).trans failure

end FrontierResearch.SortedBody
