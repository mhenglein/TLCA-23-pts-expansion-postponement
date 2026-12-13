import FrontierResearch.ExtraArgument.Early.Seeds

namespace FrontierResearch.ExtraArgument.Early
open Tm Regular Literal
open PairWitness (up)
open PairWitness.Stages (combine)
open HeadCall (CanType)
open Delay (P)
variable {φ : Env} {j : Nat}

theorem hTyped (g : Means table φ) (hj : j = 1 ∨ j = 0) (n : Nat) :
    CanType P (base φ) (read φ (H j n)) := by
  have r := xReady g (validBase g)
  have h := Frame.iterate r (hStart g hj) (checked g (hShape hj)) (xSupply g r.valid) n
  have eq : read φ (H j n) = (indices φ).iter (read φ (H j 0)) n := by
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [H.eq_2, readPlus g, ih]; rfl
  rw [eq]
  exact ⟨_, h⟩

theorem cTyped (g : Means table φ) (hj : j = 1 ∨ j = 0) (n : Nat) :
    CanType P (base φ) (read φ (C j n)) := by
  have r := pReady g (validBase g)
  have h := Frame.iterate r (cStart g hj) (checked g (cShape hj)) (pSupply g (validBase g)) n
  have eq : read φ (C j n) = (predicates φ).iter (read φ (C j 0)) n := by
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [C.eq_2, readStep g, ih]; rfl
  rw [eq]
  exact ⟨_, h⟩

def raw (φ : Env) (j i : Nat) := read φ (stage j i)

theorem opens (g : Means table φ) (i : Nat) :
    Red (raw φ 1 i) (pi (raw φ 1 (i+1)) (app (up (raw φ 0 (i+1))) (var 0))) := by
  have p := readRed g.closed (unfoldStage 1 i (.inl rfl))
  change Red _ (read φ (node (stage 1 (i+1)) (stage 0 (i+1)))) at p
  unfold node up at p
  simp only [Literal.read, readRen g.closed] at p
  exact p

theorem ordinary (g : Means table φ) (i : Nat) : D P (base φ) (raw φ 1 i) star := by
  induction i with
  | zero => exact Subject.sound (seed g)
  | succ n ih =>
    obtain ⟨_, h⟩ := domain (Subject.reduction ih (opens g n))
    exact h

private def Possible (Γ : List Raw) (m : Raw) :=
  ∀ ⦃T⦄, D P Γ m T → CanType P Γ m

private theorem applyOne {Γ : List Raw} {m a : Raw} (c : Possible Γ m)
    (b : CanType P Γ a) : Possible Γ (app m a) := by
  intro T d
  cases Uniqueness.view d with
  | app f _ _ => exact combine d (c f) b

private theorem spine (g : Means table φ) (hj : j = 1 ∨ j = 0) (n : Nat)
    {Γ : List Raw} (ρ : Nat → Nat)
    (move : ∀ {m}, CanType P (base φ) m → CanType P Γ (m.ren ρ)) :
    Possible Γ ((raw φ j n).ren ρ) := by
  have c : Possible Γ ((read φ (C j n)).ren ρ) := fun _ _ => move (cTyped g hj n)
  have a := applyOne c (move (closedName g (validBase g) (i := 7) (by decide)))
  have b := applyOne a (move (closedName g (validBase g) (i := 8) (by decide)))
  have u := applyOne b (move (hTyped g (.inl rfl) n))
  have v := applyOne u (move (hTyped g (.inr rfl) n))
  have w := applyOne v (move (cTyped g (.inl rfl) (n+1)))
  exact applyOne w (move (cTyped g (.inr rfl) (n+1)))

theorem rawTyped (g : Means table φ) (i : Nat) : R P (base φ) (raw φ 1 i) star := by
  have p := spine g (.inl rfl) i (Γ := base φ) id (by
    intro m h
    rw [Spines.renId]
    exact h)
  rw [Spines.renId] at p
  exact atSort (ordinary g i) (p (ordinary g i))

theorem bodyTyped (g : Means table φ) (i : Nat) :
    R P (raw φ 1 (i+1) :: base φ) (app (up (raw φ 0 (i+1))) (var 0)) star := by
  have t := rawTyped g (i+1)
  have p := spine g (.inr rfl) (i+1) (Γ := raw φ 1 (i+1) :: base φ) Nat.succ (by
    rintro m ⟨_, h⟩
    exact ⟨_, .wk h t⟩)
  obtain ⟨_, r⟩ := codomain (Subject.reduction (ordinary g i) (opens g i))
  exact atSort r (applyOne p ⟨_, .start t⟩ r)

end FrontierResearch.ExtraArgument.Early
