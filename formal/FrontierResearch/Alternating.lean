import FrontierResearch.Spines

namespace FrontierResearch.Alternating
open Spines
universe u

structure Node (S : Type u) where
  ctx : List (Tm S)
  term : Tm S
  type : Tm S

abbrev Pool (S : Type u) := Node S → Prop
variable {S : Type u} {P : Spec S} {K J : Pool S} {x : Node S}

def Incl (K J : Pool S) := ∀ ⦃x⦄, K x → J x

theorem Incl.trans {I : Pool S} (h : Incl I K) (g : Incl K J) : Incl I J :=
  fun _ t => g (h t)

def usePool (K : Pool S) : Spines.Class S := fun Γ m T => K ⟨Γ, m, T⟩

/-- A legal, sorted argument tested against every future list from K. -/
def F (P : Spec S) (K : Pool S) : Pool S := fun x =>
  D P x.ctx x.term x.type ∧ (∃ s, D P x.ctx x.type (.sort s)) ∧
    Safe P (usePool K) x.ctx x.term x.type

theorem anti (P : Spec S) (h : Incl K J) : Incl (F P J) (F P K) := by
  rintro x ⟨d, s, g⟩
  refine ⟨d, s, ?_⟩
  intro Δ ρ w args U path
  exact g w (path.mono (fun k => h k))

/-- Intersection of the classes containing their image under F twice. -/
def low (P : Spec S) : Pool S := fun x =>
  ∀ J : Pool S, Incl (F P (F P J)) J → J x

def high (P : Spec S) := F P (low P)

theorem close (P : Spec S) : Incl (F P (high P)) (low P) := by
  intro x h J j
  exact j (anti P (anti P (K := low P) (fun _ l => l J j)) h)

theorem openLow (P : Spec S) : Incl (low P) (F P (high P)) := by
  intro x h
  exact h _ (anti P (anti P (close P)))

theorem included (P : Spec S) : Incl (low P) (high P) := by
  intro x h
  exact h _ (anti P (openLow P))

theorem fixed (l : Incl K (F P K)) (r : Incl (F P K) K) : EP P :=
  Spines.sufficient (K := usePool K) {
    reflect := fun h => (l h).2.2
    accept := fun d s g => r ⟨d, ⟨_, s⟩, g⟩ }

/-- The second test need not admit untyped arguments. -/
theorem collapse (ep : EP P) : Incl (high P) (low P) := by
  intro x h
  refine close P ⟨h.1, h.2.1, ?_⟩
  intro Δ ρ w args U path
  exact (Spines.necessary ep).reflect h.1 w (path.mono (fun a => a.1))

theorem criterion (P : Spec S) : EP P ↔ Incl (high P) (low P) :=
  ⟨collapse, fun h => fixed (K := low P) (included P) h⟩

end FrontierResearch.Alternating
