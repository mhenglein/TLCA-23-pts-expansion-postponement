import NeutralLoss
import FrontierResearch.LoopTest

namespace FrontierResearch.NeutralReflect.Control
open Tm Regular Loop LoopTest
open Delay (P)
open ExtraArgument.Fixed (NF NonLam)
open PrincipalSupply (WN Weak)
variable {m F a A B T : Term}

def normal : Term → Bool
  | .sort _ | .var _ => true
  | .lam a b | .pi a b => normal a && normal b
  | .app f a => (match f with | .lam _ _ => false | _ => true) && normal f && normal a

theorem normalSound (m : Term) : normal m = true → NF m := by
  induction m with
  | sort => exact fun _ => .sort
  | var => exact fun _ => .var
  | lam _ _ i j =>
    simp only [normal, Bool.and_eq_true]
    exact fun h => .lam (i h.1) (j h.2)
  | pi _ _ i j =>
    simp only [normal, Bool.and_eq_true]
    exact fun h => .pi (i h.1) (j h.2)
  | app f a i j =>
    simp only [normal, Bool.and_eq_true]
    rintro ⟨⟨k, h⟩, l⟩
    refine .app (i h) (j l) ?_
    intro _ _ e
    subst f
    cases k

def rounds : Nat → Term → Term
  | 0, m => m
  | k+1, m => dev (rounds k m)

theorem develops (k : Nat) (m : Term) : Red m (rounds k m) := by
  induction k with
  | zero => exact .refl
  | succ _ i => exact i.trans (Par.id _).triangle.red

def leftPart := rounds 13 (app (app lemmaH delta) proofH)
def rightPart := rounds 3 (step lemmaH)

theorem parts : Red seed (app leftPart rightPart) :=
  .app (develops 13 _) (develops 3 _)

def checkParts (f a : Term) : Bool :=
  match f with
  | .lam _ (.pi _ _) => normal f && normal a
  | _ => false

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem checked : checkParts leftPart rightPart = true := by rfl

theorem fromParts {f : Term} (k : checkParts f a = true)
    (r : Red seed (app f a)) : Generated P [] seed := by
  have g := Subject.reduction (Subject.sound Certify.typed) r
  cases f with
  | lam X b =>
    cases b with
    | pi Y Z =>
      change (normal (lam X (pi Y Z)) && normal a) = true at k
      obtain ⟨j, n⟩ := Bool.and_eq_true_iff.mp k
      cases Uniqueness.view g with
      | app d y _ =>
        cases Uniqueness.view d with
        | abs body ty eq =>
          obtain ⟨_, dom⟩ := domain ty
          have arg := Has.conv rfl y dom (Uniqueness.piParts eq).1.symm
          cases Uniqueness.view body with
          | prod left right rule _ =>
            exact generatedCall (normalSound _ j) (normalSound _ n)
              (.prod (u := ()) dom (.prod left right rule) trivial) arg (r.trans .beta)
    | _ => cases k
  | _ => cases k

theorem generated : Generated P [] seed := fromParts checked parts

theorem impossible (T : Term) (n : NF T) (k : Live T) : False := by
  obtain ⟨_, X, d, l⟩ := expose k
  have h := n.frozen d
  subst T
  cases n with
  | pi _ b =>
    cases b with
    | app _ a _ =>
      cases a with
      | lam nx _ => exact impossible X nx l
termination_by sizeOf T

theorem noForm : ¬ WN seed := by
  rintro ⟨_, l, n⟩
  exact impossible _ n (liveSeed.change (.red l))

theorem roots {f : Term} (k : checkParts f a = true) : NF f ∧ NF a := by
  cases f with
  | lam X b =>
    cases b with
    | pi Y Z =>
      change (normal (lam X (pi Y Z)) && normal a) = true at k
      obtain ⟨j, n⟩ := Bool.and_eq_true_iff.mp k
      exact ⟨normalSound _ j, normalSound _ n⟩
    | _ => cases k
  | _ => cases k

theorem shallowSeed : ReachesShallow seed :=
  ⟨_, parts, .call (roots checked).1 (roots checked).2⟩

theorem strictRoot : ReachesShallow seed ∧ ¬ WN seed := ⟨shallowSeed, noForm⟩

theorem strict : Built P [seed] ∧ ¬ Weak [seed] := by
  refine ⟨.cons .nil Certify.typed generated, ?_⟩
  intro w
  exact noForm (PrincipalSupply.lower (w .zero))

end FrontierResearch.NeutralReflect.Control
