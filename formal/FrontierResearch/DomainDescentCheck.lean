import FrontierResearch.DomainDescentFinal

namespace FrontierResearch.DomainDescent
open Tm Regular
open NormalTelescope (Rules closed closedRen)
open BareResult (Bare)
open NormalReturn (arr)
open ExtraArgument.Fixed (NF)
open ActualIdentity (ident)
open DependentRead (Family)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e s t : S} {A B Y V : Tm S}
  {v a b c f g h n r x y : Tm S} {σ : Nat → Tm S} {i k : Nat}

theorem variableTest (P : Spec S) (i : Nat) : Safe P (var i) ↔ EP P := by
  constructor
  · intro h
    apply (ResidualCall.criterion P).mpr
    intro Γ A V a s x r y
    exact h (σ := fun _ => A) .refl x r y
  · intro h σ A Γ s V a _ x r y
    exact (ResidualCall.criterion P).mp h x r y

theorem identityTest (P : Spec S) (e : S) : Good P (ClosedReturn.identity e) ↔ EP P := by
  constructor
  · intro h
    cases h with
    | lam _ _ b => cases b with | lam k _ _ => exact (variableTest P 0).mp k
  · intro h
    exact .lam (shut .sort (fun _ => rfl)) .sort (.lam ((variableTest P 0).mpr h) .var .var)

def lastApp (e : S) := pi (arr (sort e) (sort e)) (app (var 0) (sort e))
def expanded (e : S) := app (ident (sort e)) (lastApp e)

theorem lastTyped (r : Rules P e) : R P [] (lastApp e) (sort e) := by
  have y : R P [] (sort e) (sort e) := .ax r.ax
  have v := SingleChange.arrow r y y
  have k := Has.start v
  rw [closedRen v] at k
  exact .prod v (.app (B := sort e) k (.wk y v)) (r.rule _)

theorem check (r : Rules P e) :
    R P [] (expanded e) (sort e) ∧ Safe P (expanded e) ∧ ¬ NF (expanded e) ∧
    ∀ Y, Family P e Y → NF Y → ¬ Conv (expanded e) Y := by
  have t := lastTyped r
  have v : R P [] (expanded e) (sort e) :=
    .app (B := sort e) (ActualIdentity.identity r (.ax r.ax)) t
  have g : Good P (expanded e) :=
    .app (.lam (shut .sort (fun _ => rfl)) .sort .var)
      (.pi (.pi .sort .sort) (.app .var .sort))
  have a : Red (expanded e) (lastApp e) := .beta (b := var 0)
  have y : Bare (lastApp e) := .prod (.prod .sort .sort) (.app .var .sort)
  refine ⟨v, shut g (closed v), fun n => ActualIdentity.noStep n .beta, ?_⟩
  intro Y k n c
  have eq : lastApp e = Y := n.frozen (y.down (c.symm.trans (.red a)))
  cases k with
  | leaf | base => cases eq
  | bind _ _ _ _ b => cases eq; cases b
  | @arrow _ _ _ _ B _ _ _ =>
    have t := (Tm.pi.inj eq).2
    cases B with
    | app f a => cases f <;> cases t
    | _ => cases t

end FrontierResearch.DomainDescent
