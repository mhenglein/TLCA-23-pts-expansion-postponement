import FrontierResearch.PrefixControl
import FrontierResearch.CompatibleSubstitutions.FixedBody

namespace FrontierResearch.VariableArgument
open Tm Regular BareResult PrefixCalls
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {A B T U X Y : Tm S} {s : S} {k : Nat}

/-- Work at level zero in the current context, including any product
    declarations already crossed. Outside the path the domain stays put. -/
inductive Change : Tm S → Tm S → Prop
  | walk {T U : _} : Walk 0 T U → Change T U
  | under {A B Y : _} : Change B Y → Change (pi A B) (pi A Y)

theorem Change.refl (T : Tm S) : Change T T := .walk .nil

theorem Change.red (h : Change T U) : Red T U := by
  induction h with
  | walk p => exact p.red
  | under _ i => exact .pi .refl i

theorem Change.sorting (h : Change T U) (d : R P Γ T (sort s)) : R P Γ U (sort s) := by
  induction h generalizing Γ s with
  | walk p => exact p.sorting d
  | under _ i =>
    obtain ⟨_,_,a,b,r⟩ := Pair.form d
    exact .prod a (i b) r

theorem Change.ren (h : Change T U) (ρ : Nat → Nat) : Change (T.ren ρ) (U.ren ρ) := by
  induction h generalizing ρ with
  | walk p =>
    rw [ren_as_sub,ren_as_sub]
    exact .walk (p.sub (fun i _ => ⟨ρ i,Nat.zero_le _,rfl⟩))
  | under _ i => exact .under (i _)

theorem Change.plug (h : Change T U) (i : Nat) :
    Change (T.inst (var i)) (U.inst (var i)) := by
  let ρ : Nat → Nat := fun | 0 => i | j+1 => j
  have q : single (var (S := S) i) = fun j => var (ρ j) := by
    funext j; cases j <;> rfl
  unfold inst
  rw [q,← ren_as_sub,← ren_as_sub]
  exact h.ren _

theorem Change.project (h : Change T U) (d : Red T X) :
    ∃ V, Change X V ∧ Red U V := by
  induction h generalizing X with
  | walk p =>
    obtain ⟨_,g,r⟩ := p.project d
    exact ⟨_,.walk g,r⟩
  | under _ i =>
    obtain ⟨_,_,rfl,l,k⟩ := d.pi_inv
    obtain ⟨_,g,r⟩ := i k
    exact ⟨_,.under g,.pi l r⟩

private theorem fields (p : Walk k (pi A B) U) :
    ∃ X Y, U = pi X Y ∧ Red A X ∧ Walk (k+1) B Y := by
  generalize g : pi A B = m at p
  induction p generalizing A B with
  | nil => exact ⟨_,_,g.symm,.refl,.nil⟩
  | cons x _ i =>
    cases g
    cases x with
    | pi a b =>
      obtain ⟨_,_,e,l,c⟩ := i rfl
      have k : DelayedTree.more (fun _ => True) = (fun _ => True) := by
        funext j; cases j <;> rfl
      have v : lift (var : Nat → Tm S) = var := by funext j; cases j <;> rfl
      rw [k,v] at b
      exact ⟨_,_,e,(DelayedTree.AtLevel.reduction a).trans l,.cons b c⟩

theorem Change.product (h : Change (pi A B) U) :
    ∃ X Y, U = pi X Y ∧ Red A X ∧ Change B Y := by
  cases h with
  | walk p =>
    obtain ⟨_,_,rfl,l,c⟩ := fields p
    have w := c.sub (l := 0) (σ := var) (fun i _ => ⟨i,Nat.zero_le _,rfl⟩)
    rw [sub_id,sub_id] at w
    exact ⟨_,_,rfl,l,.walk w⟩
  | under q => exact ⟨_,_,rfl,.refl,q⟩

open PrefixCalls.Control (wide slim)

/-- The four-binder example is stuck for Walk 0 but a product assignment
    can change precisely at the occurrence inside those binders. -/
theorem strict (e : S) : Change (wide e) (slim e) ∧
    ¬ ∃ T, Walk 0 (wide e) T ∧ Red (slim e) T :=
  ⟨.under (.under (.under (.under (.walk (probe (by decide)))))),PrefixCalls.Control.noJoin e⟩

/-- Closure under arbitrary substitution already fails on the open probe.
    The variable at index 3 is replaced with the closed product above. -/
theorem substitutionFails (e : S) :
    ∃ m n : Tm S, Change m n ∧ ∃ σ, ¬ Change (m.sub σ) (n.sub σ) := by
  let σ := fun i => if i = 3 then wide e else var i
  refine ⟨Probe.W,Probe.V,.walk (probe (by decide)),σ,?_⟩
  change ¬ Change (call (wide e)) Probe.V
  intro h
  cases h with
  | walk w =>
    cases Rigid.walk (Rigid.call (Control.locked e) (Control.unstable e)) w

end FrontierResearch.VariableArgument
