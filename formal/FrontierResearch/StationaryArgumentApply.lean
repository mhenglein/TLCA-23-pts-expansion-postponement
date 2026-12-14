import FrontierResearch.StationaryArgumentMap

namespace FrontierResearch.StationaryArgument
open Tm Regular Repair DelayedTree PrefixCalls VariableArgument
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {m n A B a f : Tm S} {σ : Nat → Tm S} {k l : Nat}

private def maps : MapRule S where
  rel d e σ := match d, e with
    | some k, some l => Safe k l σ
    | _, _ => False
  up := by
    intro d e σ h
    cases d <;> cases e <;> try exact False.elim h
    exact Safe.up h
  keep := by
    intro d e σ T h p
    cases d <;> cases e <;> try exact False.elim h
    exact Safe.stable h p

theorem walk (w : Walk k m n) (h : Safe k l σ) :
    Walk l (m.sub σ) (n.sub σ) := by
  induction w with
  | nil => exact .nil
  | cons c _ i => exact .cons (c.subOf maps h) i

theorem substitute (c : Change m n) (h : ∀ i, Inert (σ i)) :
    Change (m.sub σ) (n.sub σ) := by
  induction c generalizing σ with
  | walk p => exact .walk (walk p (initial h))
  | under _ i => exact .under (i (lifted h))

theorem plug (c : Change m n) (h : Inert a) : Change (m.inst a) (n.inst a) := by
  apply substitute c
  rintro (_|i)
  · exact h
  · exact variableImage _

theorem apply (g : Gets P Γ .tracked f (pi A B)) (d : Infer P Γ a A)
    (h : Inert a) : Gets P Γ .tracked (app f a) (B.inst a) := by
  obtain ⟨_,t,y⟩ := d
  obtain ⟨_,l,z⟩ := g
  obtain ⟨_,_,rfl,u,v⟩ := Change.product l
  obtain ⟨_,x,w⟩ := Conv.join ((Conv.red u).symm.trans (.red t))
  exact ⟨_,plug v h,.app (.reduce rfl z (.pi x .refl)) (.reduce rfl y w)⟩

open PrefixCalls.Control (wide slim formation)
open VariableArgument.Control (tail)

theorem atSort (e : S) (g : Gets P Γ .tracked f (pi A B))
    (d : Infer P Γ (sort e) A) :
    Gets P Γ .tracked (app f (sort e)) (B.inst (sort e)) :=
  apply g d (sortImage e)

theorem exampleSort {e : S} (r : ContextInput.Rules P e) :
    Gets P [slim e] .tracked (app (var 0) (sort e)) ((tail e).inst (sort e)) ∧
    ¬ R P [slim e] (var 0) (wide e) := by
  have v : R P [slim e] (var 0) (slim e) := .start (formation r).2
  refine ⟨atSort (A := sort e) e ⟨_,(VariableArgument.strict e).1,v⟩
    ⟨_,.refl,(valid v).sorts r.ax⟩,?_⟩
  intro h
  exact PrefixCalls.Control.noJoin e ⟨_,.nil,Pair.varInv h .zero⟩

end FrontierResearch.StationaryArgument
