import WorldAppend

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

open NormalTelescope (prod)
open HeadCall (Recover)

theorem moveProd (p : Moves Γ Δ) (q : Red m n) : Red (prod Γ m) (prod Δ n) := by
  induction p generalizing m n with
  | nil => exact q
  | cons r _ ih => exact ih (.pi r q)

theorem parts (p : Red (prod Γ m) n) :
    ∃ Δ b, Moves Γ Δ ∧ Red m b ∧ n = prod Δ b := by
  induction Γ generalizing n m with
  | nil => exact ⟨[], _, .nil, p, rfl⟩
  | cons A Γ ih =>
    obtain ⟨_, _, r, q, rfl⟩ := ih p
    obtain ⟨_, _, rfl, y, z⟩ := q.pi_inv
    exact ⟨_, _, .cons y r, z, rfl⟩

theorem build {o} (r : Rules P e) (v : Valid P .only Γ) (u : Valid P .only Δ)
    (x : Has P o (Γ ++ Δ) m (sort e)) : Has P o Δ (prod Γ m) (sort e) := by
  induction Γ generalizing m with
  | nil => exact x
  | cons A Γ ih =>
    obtain ⟨_, y⟩ := ProductHead.previous (v.vars .zero)
    have z := appendTyping y (validAppend (valid y) u)
    cases o with
    | ordinary => exact ih (valid y) (.prod (Subject.sound z) x (r.rule _))
    | only => exact ih (valid y) (.prod z x (r.rule _))

theorem body {o} (x : Has P o Δ (prod Γ m) T) :
    ∃ U, Has P o (Γ ++ Δ) m U := by
  induction Γ generalizing m with
  | nil => exact ⟨_, x⟩
  | cons A Γ ih =>
    obtain ⟨_, y⟩ := ih x
    obtain ⟨_, u⟩ := codomain y
    exact ⟨_, u⟩

theorem unpack (v : Valid P .only Γ) (x : Recover P [] (prod Γ m)) : Recover P Γ m := by
  obtain ⟨_, q, _, y⟩ := x
  obtain ⟨_, _, p, w, rfl⟩ := parts q
  obtain ⟨_, z⟩ := body y
  rw [List.append_nil] at z
  exact ⟨_, w, _, back p v z⟩

def Alive (P : Spec S) (Γ : List (Tm S)) (m : Tm S) :=
  ∀ ⦃n⦄, Red m n → Recover P Γ n

theorem descend (v : Valid P .only Γ) (x : Alive P [] (prod Γ m)) : Alive P Γ m :=
  fun _ q => unpack v (x (moveProd (refl Γ) q))

theorem fromAlive (v : Valid P .only Γ) (x : Alive P [] (prod Γ m)) : World P Γ := by
  refine ⟨v, ?_⟩
  intro Δ p
  obtain ⟨_, q, _, y⟩ := x (moveProd p .refl)
  obtain ⟨_, _, t, _, rfl⟩ := parts q
  obtain ⟨_, z⟩ := body y
  rw [List.append_nil] at z
  exact ⟨_, t, valid z⟩

theorem restoreProd (r : Rules P e) (v : World P Γ) (u : World P Δ)
    (h : ∀ ⦃Ξ⦄, Moves Γ Ξ → World P Ξ → Handles P (Ξ ++ Δ) m (sort e)) :
    Handles P Δ (prod Γ m) (sort e) := by
  intro V p
  obtain ⟨_, _, t, q, rfl⟩ := parts p
  obtain ⟨_, w, y⟩ := v.repair t
  obtain ⟨_, _, l, j, x⟩ := h (trans t w) y q
  cases j.fromSort
  exact ⟨_, _, moveProd w l, .refl, build r y.valid u.valid x⟩

theorem worldIff (r : Rules P e) (v : Valid P .only Γ) :
    World P Γ ↔ Alive P [] (prod Γ (sort e)) := by
  refine ⟨fun w _ h => ?_, fromAlive v⟩
  have a : Handles P [] (prod Γ (sort e)) (sort e) := by
    apply restoreProd r w (empty P)
    intro Ξ _ y n p
    cases p.fromSort
    exact ⟨_, _, .refl, .refl, (y.append (empty P)).valid.sorts r.ax⟩
  obtain ⟨_, _, q, _, y⟩ := a h
  exact ⟨_, q, _, y⟩

end FrontierResearch.ClosedWorld
