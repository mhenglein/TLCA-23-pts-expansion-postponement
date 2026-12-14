import FrontierResearch.VariableArgumentControl

namespace FrontierResearch.VariableArgument
open Tm Regular PrefixCalls
open HeadCall (Recover CanType)
open PairWitness (hide box)
open SortArgument (five)
open Universal (Ω)
universe u v
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {A D B T b a c X : Tm S} {e : S}

/-- A witness can choose the demand on the first variable.
    The body and argument may take independent reductions. -/
def Prepared (P : Spec S) (Γ : List (Tm S)) (A b a B : Tm S) :=
  ∃ d c D X q, Red b d ∧ Red a c ∧ Walk 0 A D ∧ Rel q D X ∧ R P Γ c X ∧
    Check P (first q) (single c) (D :: Γ) d B .loose

theorem Prepared.recover (p : Prepared P Γ A b a B) :
    ∃ d c U, Red b d ∧ Red a c ∧ Red (B.inst c) U ∧ R P Γ (d.inst c) U := by
  obtain ⟨_,_,_,_,_,l,k,_,t,h,w⟩ := p
  obtain ⟨_,g,y⟩ := (plugAt w h t).infer
  exact ⟨_,_,_,l,k,g,y⟩

theorem fromMatch (w : R P Γ (app (lam A b) a) T) (p : Match P Γ A a) :
    ∃ B, Prepared P Γ A b a B := by
  obtain ⟨_,_,f,_,_⟩ := Pair.appInv w
  obtain ⟨_,_,_,g,_⟩ := Repair.generation f
  obtain ⟨_,_,r,u,h⟩ := p
  obtain ⟨_,_,y⟩ := u.move g
  refine ⟨_,_,_,_,_,.same,.refl,r,u,Eq.refl _,h,.forget (samePlan y ?_ _)⟩
  rintro (_|i) _ _ <;> rfl

theorem fromPlan (p : CompatibleSubstitutions.Plan P CompatibleSubstitutions.older
    (A :: Γ) b B) (h : R P Γ a X) (d : Red A X) : Prepared P Γ A b a B := by
  refine ⟨_,_,A,_,.loose,.refl,.refl,.nil,d,h,(includePlan p ?_ _).1⟩
  rintro (_|i) g
  · exact False.elim (g rfl)
  · rfl

private theorem reduceBody {d : Tm S} (l : Red b d) (k : Red a c) :
    Red (b.inst a) (d.inst c) := (Root.arg b k).trans (l.sub (single c))

def Calls (P : Spec S) :=
  ∀ {Γ A b a T}, R P Γ (app (lam A b) a) T →
    (∀ B, ¬ Prepared P Γ A b a B) →
    (∀ V, Red (b.inst a) V → ¬ Walk 0 (app (lam A b) a) V) →
    Recover P Γ (b.inst a)

theorem calls : HeadCall.Test P ↔ Calls P := by
  refine ⟨fun t _ _ _ _ _ w _ _ => t w,?_⟩
  intro h Γ A b a T w
  apply Classical.byContradiction
  intro bad
  apply bad
  apply h w
  · intro B p
    obtain ⟨_,_,_,l,k,_,y⟩ := p.recover
    exact bad ⟨_,reduceBody l k,_,y⟩
  · intro V l u
    obtain ⟨_,_,j⟩ := u.preserve w
    exact bad ⟨_,l,_,j⟩

theorem allCalls : (∀ (I : Type v) (H : Spec I), EP H) ↔ Calls Ω :=
  HeadCall.universal.trans calls

theorem singleCalls : EP Delay.P ↔ Calls Delay.P :=
  HeadCall.single.trans calls

/-- In the five-node version, demand the known sort on the replayed body. -/
def Remaining (P : Spec S) (e : S) :=
  ∀ {Γ A b a I}, R P Γ (hide e A b a) (sort e) →
    R P Γ I (sort e) → Erasing.One I (b.inst a) →
    ¬ Match P Γ A a → ¬ Prepared P Γ A b a (sort e) →
    (∀ X Y, ¬ Walk 0 (hide e A b a) (pi X Y)) →
    (∀ V, Red (b.inst a) V → ¬ Walk 0 I V) →
    CanType P (hide e A b a :: Γ) (five e)

theorem restrict (r : ContextInput.Rules P e) :
    PrefixCalls.Remaining P e ↔ Remaining P e := by
  constructor
  · exact fun h _ _ _ _ _ w i k m _ => h w i k m
  intro h Γ A b a I w i k m u y
  apply Classical.byContradiction
  intro bad
  apply bad
  apply h w i k m _ u y
  intro p
  obtain ⟨_,_,_,l,s,d,g⟩ := p.recover
  change Red (sort e) _ at d
  rw [d.fromSort] at g
  have z := SortArgument.applyAtSort r w (PairWitness.root _ _ _ _).red
  unfold PairWitness.up at z
  rw [inst_ren_succ] at z
  have t := Has.reduce rfl z ((reduceBody l s).ren Nat.succ)
  have q := (valid t).sorts r.ax
  exact bad ⟨_,.abs (.wk t q) (.prod q (.wk (.wk g w) q) (r.rule _))⟩

theorem universal : (∀ (I : Type v) (H : Spec I), EP H) ↔ Remaining Ω none :=
  PrefixCalls.universal.trans (restrict ContextForce.rules)

theorem diagonal : EP Delay.P ↔ Remaining Delay.P () :=
  PrefixCalls.diagonal.trans (restrict ⟨trivial,fun _ => trivial⟩)

open PrefixCalls.Control (wide slim)

theorem exampleReady (r : ContextInput.Rules P e) :
    Prepared P [slim e] (wide e) (Control.body e) (var 0) (wide e) :=
  ⟨_,_,_,_,.tracked,.refl,.refl,.nil,(strict e).1,
    .start (PrefixCalls.Control.formation r).2,(Control.checked r _).forget⟩

end FrontierResearch.VariableArgument
