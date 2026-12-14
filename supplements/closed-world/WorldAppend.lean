import WorldContext

namespace FrontierResearch.ClosedWorld
open Tm Regular Root
open Spines (Spine feed convRen renId changeH expandH feedRed Stuck neutralStep)
open Alternating (Node Pool Incl usePool)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
open UpperCall (Moves)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M J : Pool S}
  {Γ Δ Ξ Z : List (Tm S)} {ρ τ : Nat → Nat} {j : Nat}
  {X Y A B T U f d k i m n b : Tm S} {xs : List (Tm S)}

theorem lookupAppend (l : Lookup Γ j T) (Δ : List (Tm S)) : Lookup (Γ ++ Δ) j T := by
  induction l with
  | zero => exact .zero
  | succ _ ih => exact .succ ih

theorem appendTyping {o} (h : Has P o Γ m T) (v : Valid P o (Γ ++ Δ)) :
    Has P o (Γ ++ Δ) m T := by
  have w : MapTo P o Γ (Γ ++ Δ) var := by
    refine ⟨v, ?_⟩
    intro j X l
    rw [sub_id]
    exact v.vars (lookupAppend l Δ)
  simpa only [sub_id] using transport h w

theorem validAppend (v : Valid P .only Γ) (u : Valid P .only Δ) : Valid P .only (Γ ++ Δ) := by
  induction Γ with
  | nil => exact u
  | cons A Γ ih =>
    obtain ⟨_, x⟩ := ProductHead.previous (v.vars .zero)
    have k := ih (valid x)
    exact k.extend (appendTyping x k)

theorem split (p : Moves (Γ ++ Δ) Ξ) :
    ∃ Γ' Δ', Moves Γ Γ' ∧ Moves Δ Δ' ∧ Ξ = Γ' ++ Δ' := by
  induction Γ generalizing Ξ with
  | nil => exact ⟨[], _, .nil, p, rfl⟩
  | cons A Γ ih =>
    cases p with
    | cons q r =>
      obtain ⟨_, _, h, i, rfl⟩ := ih r
      exact ⟨_, _, .cons q h, i, rfl⟩

theorem appendMoves (q : Moves Γ Δ) (r : Moves Ξ Z) : Moves (Γ ++ Ξ) (Δ ++ Z) := by
  induction q with
  | nil => exact r
  | cons h _ i => exact .cons h i

theorem World.append (v : World P Γ) (u : World P Δ) : World P (Γ ++ Δ) := by
  refine ⟨validAppend v.valid u.valid, ?_⟩
  intro Ξ p
  obtain ⟨_, _, q, r, rfl⟩ := split p
  obtain ⟨_, q', a⟩ := v.later q
  obtain ⟨_, r', c⟩ := u.later r
  exact ⟨_, appendMoves q' r', validAppend a c⟩

theorem World.tail (v : World P (A :: Γ)) : World P Γ := by
  obtain ⟨_, x⟩ := ProductHead.previous (v.valid.vars .zero)
  refine ⟨Regular.valid x, ?_⟩
  intro Δ p
  obtain ⟨_, r, w⟩ := v.later (.cons (Red.refl (t := A)) p)
  cases r with
  | cons _ y =>
    obtain ⟨_, d⟩ := ProductHead.previous (w.vars .zero)
    exact ⟨_, y, Regular.valid d⟩

theorem left (v : World P Γ) (u : World P Δ) : Map P Γ (Γ ++ Δ) id := by
  have w := v.append u
  refine ⟨w, ?_, ?_⟩
  · intro m T d
    rw [renId, renId]
    exact appendTyping d ⟨fun h => Subject.sound (w.valid.sorts h),
      fun l => Subject.sound (w.valid.vars l)⟩
  · intro j T l
    rw [renId]
    exact ⟨_, lookupAppend l Δ, .refl⟩

theorem right (v : World P Γ) (u : World P Δ) :
    Map P Δ (Γ ++ Δ) (fun i => i + Γ.length) := by
  induction Γ with
  | nil => exact Map.self u
  | cons A Γ ih =>
    exact (ih v.tail).thenMap (weaken (v.append u))

end FrontierResearch.ClosedWorld
