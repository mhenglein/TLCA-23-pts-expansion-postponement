import FrontierResearch.SingleChangePack

namespace FrontierResearch.SingleChange
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open LambdaInput (Cofinal)
open NormalTelescope (prod feed skip dummy system)
open NormalReturn (arr)
open SupplyReturn (Raised Suffix Right layer LayerMap)
open SortWitness (NoPi NoSort)
variable {F G : Tm S → Prop} {o h : Nat}
open NormalTelescope (seven sevenNF sevenFixed ClosedSpecializes)
open ClosedReturn (Lost appendLast)
open DependentDomain (Fit Apart)
variable {lo n : Nat} {W G₀ K D₀ Q : Tm S}
variable {N : Nat}
open NormalTelescope (check checkSorted dummySort closedRen anywhere)
open TwinStream (Head)
open NormalTelescope (wrap closed closeProd finish abs feedSub feedRen)
variable {H I J D : Tm S}

theorem variables (v : Valid P .only Γ) (w : Valid P .only Δ) :
    Supply P Γ (Γ ++ Δ) var :=
  ⟨concat v w, fun _ _ => .var, fun l =>
    ⟨_, (concat v w).vars (includeVars l Δ), by rw [sub_id]; exact .red .refl⟩⟩

theorem beforeVars (g : R P [] T (sort p)) (l : Lookup Δ i T) (Γ : List (Tm S)) :
    Lookup (Γ ++ Δ) (Γ.length + i) T := by
  induction Γ with
  | nil => simpa using l
  | cons A _ j =>
    rw [List.length_cons, Nat.succ_add]
    have h := Lookup.succ (X := A) j
    rw [closedRen g] at h
    exact h

/-- The spine inversion of C088 also works starting from a principal
    application instead of a variable. -/
theorem feeds (Z : List (Tm S)) (σ : Nat → Tm S)
    (l : ∀ {X}, R P Γ f X → Red ((prod Z T).sub (skip Z σ)) X)
    (d : R P Γ (feed Z σ f) U) : Red (T.sub σ) U := by
  induction Z generalizing σ T U with
  | nil => exact l d
  | cons A Z ih =>
    obtain ⟨_, _, x, _, w⟩ := Pair.appInv d
    have k := ih (T := pi A T) (tail σ) l x
    obtain ⟨_, _, eq, _, u⟩ := k.pi_inv
    cases eq
    rw [← finish T σ]
    exact (u.sub (Tm.single _)).trans w

def spine (Γ : List (Tm S)) :=
  feed Γ var (app (var (Γ.length+1)) (var Γ.length))

theorem spineNF (v : Valid P .only Γ) : NF (spine Γ) ∧ NonLam (spine Γ) :=
  (variables v Tel.nil.valid).normal (.app .var .var (by intro _ _ h; cases h))
    (by intro _ _ h; cases h)

theorem arrow (r : Rules P e) (l : R P [] L (sort e)) (u : R P [] U (sort e)) :
    R P [] (arr L U) (sort e) := .prod l (.wk u l) (r.rule _)

theorem pairValid (r : Rules P e) (l : R P [] L (sort e)) (u : R P [] U (sort e)) :
    Valid P .only [L, arr L U] :=
  (Tel.nil.valid.extend (arrow r l u)).extend
    (anywhere l (Tel.nil.valid.extend (arrow r l u)))


theorem firstVar (j : R P [] A (sort p)) (Δ : List (Tm S)) :
    Lookup (A :: Δ) 0 A := by
  have l : Lookup (A :: Δ) 0 (A.ren Nat.succ) := .zero
  rwa [closedRen j] at l

theorem entry (j : R P [] A (sort p)) (Γ : List (Tm S)) (B : Tm S) :
    Lookup (Γ ++ [B, A]) (Γ.length+1) A := by
  have l := Lookup.succ (X := B) (firstVar j [])
  rw [closedRen j] at l
  exact beforeVars j l Γ

theorem run (r : Rules P e) (l : R P [] L (sort e)) (x : R P Γ U (sort e)) :
    R P (Γ ++ [L, arr L (prod Γ U)]) (spine Γ) U := by
  have z := packClosed r x
  have w := pairValid r l z
  have v := concat (valid x) w
  have h := v.vars (entry (arrow r l z) Γ L)
  have u := v.vars (beforeVars l (firstVar l _) Γ)
  have a := Has.app h u
  rw [inst_ren_succ] at a
  have g := (variables (valid x) w).use z a
  rwa [sub_id] at g

theorem origin (r : Rules P e) (l : R P [] L (sort e)) (x : R P Γ U (sort e))
    (d : R P (Γ ++ [L, arr L (prod Γ U)]) (spine Γ) T) : Red U T := by
  have z := packClosed r x
  suffices Red (U.sub var) T by rwa [sub_id] at this
  refine feeds Γ var ?_ d
  intro X f
  rw [closed z]
  obtain ⟨_, _, a, _, k⟩ := Pair.appInv f
  obtain ⟨_, _, eq, _, j⟩ := (Pair.varInv a (entry (arrow r l z) Γ L)).pi_inv
  cases eq
  have p := j.sub (Tm.single (var Γ.length))
  rw [← inst, inst_ren_succ] at p
  exact p.trans k

end FrontierResearch.SingleChange
