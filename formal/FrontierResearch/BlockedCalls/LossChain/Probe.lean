import FrontierResearch.BlockedCalls.LossChain.Fixed

namespace FrontierResearch.BlockedCalls.LossChain
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent

/-- The added argument puts a direct call of k in the syntax. The term Z
    is the translated first product of E in the extended context. -/
def probe (D₀ Z F : Tm S) :=
  lam D₀ (lam Z (lam F (app (var 1) (var 0))))

def markType (s : S) (K D₀ Z F X : Tm S) :=
  app (app (lam K (ident (sort s))) (probe D₀ Z F)) X

theorem eraseMark {s : S} {K Z F : Tm S} : Head (markType s K D₀ Z F X) X :=
  .cons (.left .root) (.cons .root .nil)

def QuietBody (b : Tm S) := ∀ σ, ¬ Hit 0 (b.sub (lift σ))

theorem quietSub (q : QuietBody b) (σ : Nat → Tm S) : QuietBody (b.sub (lift σ)) := by
  intro τ
  have e : (fun i => (lift σ i).sub (lift τ)) = lift (fun i => (σ i).sub τ) := by
    funext i
    cases i with
    | zero => rfl
    | succ j => exact sub_ren_succ (σ j) τ
  rw [sub_sub,e]
  exact q _

/-- A finite translation. The extra recursive argument at a marked
    lambda comes from the original Book, not from a recursion on size. -/
inductive Coat : Tm S → Tm S → Prop
  | var {i : Nat} : Coat (var i) (var i)
  | sort {s : S} : Coat (sort s) (sort s)
  | app {m n a b : Tm S} : Coat m n → Coat a b → Coat (app m a) (app n b)
  | pi {m n a b : Tm S} : Coat m n → Coat a b → Coat (pi m a) (pi n b)
  | plain {L b X Y : Tm S} : Coat L X → Coat b Y → QuietBody b → Coat (lam L b) (lam X Y)
  | tag {L b X Y D₀ E A B Z K H F : Tm S} {s : S} : Coat L X → Coat b Y → b ≠ var 0 →
      Head L (pi D₀ E) → Head E (pi A B) → Coat (pi A B) Z →
      Coat (lam L b) (lam (markType s K H Z F X) Y)

theorem Coat.erase (k : Coat m n) : Red n m := by
  induction k with
  | var | sort => exact .refl
  | app _ _ p q => exact .app p q
  | pi _ _ p q => exact .pi p q
  | plain _ _ _ p q => exact .lam p q
  | tag _ _ _ _ _ _ p q _ => exact .lam (eraseMark.red.trans p) q

private theorem byRen {ρ : Nat → Nat} (i : Nat) :
    var (S := S) (under ρ i) = lift (fun j => var (ρ j)) i := by
  cases i <;> rfl

theorem Coat.ren (k : Coat m n) (ρ : Nat → Nat) : Coat (m.ren ρ) (n.ren ρ) := by
  induction k generalizing ρ with
  | var => exact .var
  | sort => exact .sort
  | app _ _ u v => exact .app (u _) (v _)
  | pi _ _ u v => exact .pi (u _) (v _)
  | plain _ _ q u v =>
    refine .plain (u _) (v _) ?_
    rw [ren_as_sub,funext (byRen (ρ := ρ))]
    exact quietSub q _
  | @tag L b X Y D₀ E A B Z K H F s _ _ w h r _ u v t =>
    refine .tag (K := K.ren ρ) (H := H.ren ρ) (F := F.ren (under (under ρ))) (s := s)
      (u ρ) (v (under ρ)) ?_ (h.ren ρ) (r.ren (under ρ)) (t (under ρ))
    rw [ren_as_sub,funext (byRen (ρ := ρ))]
    exact fun e => w ((fresh _).fixed e)

private theorem up {τ : Nat → Tm S} (p : ∀ i, Coat (σ i) (τ i)) :
    ∀ i, Coat (lift σ i) (lift τ i) := by
  rintro (_|i)
  · exact .var
  exact (p i).ren _

theorem Coat.sub {τ : Nat → Tm S} (k : Coat m n) (p : ∀ i, Coat (σ i) (τ i)) :
    Coat (m.sub σ) (n.sub τ) := by
  induction k generalizing σ τ with
  | var => exact p _
  | sort => exact .sort
  | app _ _ u v => exact .app (u p) (v p)
  | pi _ _ u v => exact .pi (u p) (v (up p))
  | plain _ _ q u v => exact .plain (u p) (v (up p)) (quietSub q _)
  | @tag L b X Y D₀ E A B Z K H F s _ _ w h r _ u v t =>
    -- D₀ itself may change differently on the two sides. Only its place
    -- under a fresh binder matters to the embedded report.
    exact .tag (K := K.sub τ) (H := H.sub τ) (F := F.sub (lift (lift τ))) (s := s)
      (u p) (v (up p)) (fun e => w ((fresh _).fixed e))
      (mapHead h σ) (mapHead r (lift σ)) (t (up p))

end FrontierResearch.BlockedCalls.LossChain
