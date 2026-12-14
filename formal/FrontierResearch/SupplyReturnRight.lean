import FrontierResearch.SupplyReturn

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalReturn (arr arrRen)
open SortWitness (NoPi)
open NormalTelescope (prod)

/-- Only the right branch is constrained. Domains may be dependent. -/
inductive Right : Tm S → Prop where
  | leaf {X : Tm S} : NF X → NoPi X → Right X
  | arrow {A B : Tm S} : NF A → Right B → Right (arr A B)

theorem Right.nf (h : Right X) : NF X := by
  induction h with
  | leaf v _ => exact v
  | arrow a _ b => exact .pi a (b.ren _)

theorem Right.ren (h : Right X) (ρ : Nat → Nat) : Right (X.ren ρ) := by
  induction h with
  | leaf v p => exact .leaf (v.ren _) (NormalReturn.noPiRen v p _)
  | arrow a _ b => rw [arrRen]; exact .arrow (a.ren _) b

theorem Right.parts (h : Right (pi A B)) : ∃ Y, B = sh Y ∧ Right Y := by
  cases h with
  | leaf _ p => exact (p .refl).elim
  | arrow _ b => exact ⟨_, rfl, b⟩

theorem Simple.right (h : Simple i X) : Right X := by
  induction h with
  | leaf v p => exact .leaf v p
  | arrow a _ _ b => exact .arrow a.nf b

theorem Suffix.right (h : Suffix X Y) (v : Right X) : Right Y := by
  induction h with
  | self => exact v
  | @next A B _ a =>
    obtain ⟨_, eq, b⟩ := a.parts
    have g := congrArg (fun t : Tm S => t.ren Nat.pred) eq
    unfold sh at g
    rw [Thin.lower, Thin.lower] at g
    rwa [g]

theorem Link.rightSort (h : Link X T U) (v : Right X) (x : R P Γ X (sort s))
    (y : R P Γ T (sort t)) : R P Γ U (sort t) := by
  induction h generalizing Γ t with
  | same => exact y
  | atEnd k c =>
    obtain ⟨_, u⟩ := k.sorted x
    have n := (k.right v).nf
    exact n.retype u (Subject.reduction (Subject.sound y) (n.down c))
  | cod _ a =>
    obtain ⟨_, _, g, b, rule⟩ := Pair.form y
    exact .prod g (a (v.ren _) (.wk x g) b) rule

theorem Link.rightApp (h : Link X (pi A B) U) (v : Right X) (x : R P Γ f U)
    (g : R P Γ a Y) (c : Conv Y A) :
    ∃ V, Link X (B.inst a) V ∧ R P Γ (app f a) V := by
  cases h with
  | same => exact ⟨_, .same, NormalTelescope.applyConv x g c⟩
  | cod z => exact ⟨_, z.inst a, NormalTelescope.applyConv x g c⟩
  | atEnd k eq =>
    have p := k.right v
    obtain ⟨D, C, rfl, l, b⟩ := (p.nf.down eq).pi_inv
    obtain ⟨V, rfl, _⟩ := p.parts
    have u := NormalTelescope.applyConv x g (c.trans (.red l))
    have j := b.sub (single a)
    rw [inst_ren_succ] at u
    rw [← Tm.inst, ← Tm.inst, inst_ren_succ] at j
    exact ⟨_, .atEnd (.next k) (.red j), u⟩

end FrontierResearch.SupplyReturn
