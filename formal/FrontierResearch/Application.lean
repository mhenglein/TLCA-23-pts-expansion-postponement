import FrontierResearch.Repair

namespace FrontierResearch.Application
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {A B T m : Tm S} {s : S}

/-- Keep a common prefix. Reduce each later declaration, checking the new
    declaration at some sort in the new prefix. -/
inductive Narrow (P : Spec S) : List (Tm S) → List (Tm S) → Prop
  | same {Ξ} : Narrow P Ξ Ξ
  | cons {Ξ Ψ X Y t} : Narrow P Ξ Ψ → Red X Y → R P Ψ Y (sort t) →
      Narrow P (X :: Ξ) (Y :: Ψ)

theorem Narrow.validTarget (n : Narrow P Γ Δ) (v : Valid P .only Γ) : Valid P .only Δ := by
  cases n with
  | same => exact v
  | cons _ _ h => exact (valid h).extend h

theorem Narrow.lookup {i} (n : Narrow P Γ Δ) (l : Lookup Γ i A) :
    ∃ B, Lookup Δ i B ∧ Red A B := by
  induction n generalizing i A with
  | same => exact ⟨_, l, .refl⟩
  | cons _ r _ ih =>
    cases l with
    | zero => exact ⟨_, .zero, r.ren _⟩
    | succ g =>
      obtain ⟨_, k, p⟩ := ih g
      exact ⟨_, .succ k, p.ren _⟩

/-- Record only what an R typing can tell us before any trailing reductions.
    No information about application is needed for this inversion. -/
private inductive View (P : Spec S) (Ξ : List (Tm S)) : Tm S → Tm S → Prop
  | variableAt {x U V} : Lookup Ξ x U → Red U V → View P Ξ (.var x) V
  | axiomAt {u v V} : P.ax u v → Red (.sort v) V → View P Ξ (.sort u) V
  | productAt {X Y u v w V} : R P Ξ X (.sort u) → R P (X :: Ξ) Y (.sort v) →
      P.rule u v w → Red (.sort w) V → View P Ξ (.pi X Y) V
  | lambdaAt {X y Y V} : Red (.pi X Y) V → View P Ξ (.lam X y) V
  | appAt {f x V} : View P Ξ (.app f x) V

private theorem view (h : R P Γ m T) : View P Γ m T := by
  induction h with
  | ax a => exact .axiomAt a .refl
  | start => exact .variableAt .zero .refl
  | prod ha hb r => exact .productAt ha hb r .refl
  | abs => exact .lambdaAt .refl
  | app => exact .appAt
  | conv bad => cases bad
  | wk _ hx ih _ =>
    cases ih with
    | variableAt l r => exact .variableAt (.succ l) (r.ren _)
    | axiomAt a r => exact .axiomAt a (r.ren _)
    | productAt ha hb rule r =>
      exact .productAt (.wk ha hx) (below hb hx) rule (r.ren _)
    | lambdaAt r => exact .lambdaAt (r.ren _)
    | appAt => exact .appAt
  | reduce _ _ q ih =>
    cases ih with
    | variableAt l r => exact .variableAt l (r.trans q)
    | axiomAt a r => exact .axiomAt a (r.trans q)
    | productAt ha hb rule r => exact .productAt ha hb rule (r.trans q)
    | lambdaAt r => exact .lambdaAt (r.trans q)
    | appAt => exact .appAt

private theorem fromVar {x} (r : Red (var x) T) : T = var x := by
  generalize e : (var x : Tm S) = u at r
  rw [← e]
  induction r with
  | refl => exact e.symm
  | trans _ _ i j => exact j (i e).symm
  | _ => cases e

def Apps (P : Spec S) :=
  ∀ Γ Δ f a s U, Narrow P Γ Δ → R P Γ (app f a) (sort s) → Red (app f a) U →
    ∃ V, Red U V ∧ R P Δ V (sort s)

theorem cofinal (apps : Apps P) (n : Narrow P Γ Δ) (h : R P Γ m (sort s)) (r : Red m T) :
    ∃ V, Red T V ∧ R P Δ V (sort s) := by
  induction m generalizing Γ Δ T s with
  | app f a => exact apps _ _ _ _ _ _ n h r
  | lam =>
    cases view h with
    | lambdaAt p =>
      obtain ⟨_, _, e, _, _⟩ := p.pi_inv
      cases e
  | sort =>
    cases view h with
    | axiomAt ax p =>
      cases p.fromSort
      rw [r.fromSort]
      exact ⟨_, .refl, (n.validTarget (valid h)).sorts ax⟩
  | var =>
    cases view h with
    | variableAt l p =>
      obtain ⟨_, k, q⟩ := n.lookup l
      obtain ⟨_, z, w⟩ := Conv.join (.trans (.symm (.red q)) (.red p))
      rw [w.fromSort] at z
      rw [fromVar r]
      exact ⟨_, .refl, .reduce rfl ((n.validTarget (valid h)).vars k) z⟩
  | pi A B i j =>
    cases view h with
    | productAt ha hb rule p =>
      cases p.fromSort
      obtain ⟨_, _, rfl, ra, rb⟩ := r.pi_inv
      obtain ⟨_, sa, da⟩ := i n ha ra
      obtain ⟨_, sb, db⟩ := j (.cons n (ra.trans sa) da) hb rb
      exact ⟨_, .pi sa sb, .prod da db rule⟩

theorem products (apps : Apps P) : Repair.Cofinal P := by
  intro Γ A B C s hp r
  cases view hp with
  | productAt ha hb rule _ =>
    obtain ⟨_, cf, hf⟩ := cofinal apps .same hb r
    exact ⟨_, _, cf, .prod ha hf rule⟩

theorem sufficient (apps : Apps P) : EP P :=
  Repair.sufficient (products apps)

end FrontierResearch.Application
