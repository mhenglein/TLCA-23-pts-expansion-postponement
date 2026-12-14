import FrontierResearch.NormalTelescopeFixed

namespace FrontierResearch.NormalTelescope
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}
open NormalReturn (arr arrRen)

open SortArgument (five)

theorem genericSeven (r : Rules P e) (y : R P Z E (sort e)) :
    R P (sh (check e E) :: dummy e E :: Z) (seven e) (sort e) := by
  have a := Has.wk (checkSorted r y) (dummySort r y)
  exact .app (.start a) (.wk (genericFive r y) a)

/-- Choose the checker declaration by abstracting and reapplying
    the normal telescope. It is sorted even if E(σ) has no R sort. -/
theorem changeSeven (r : Rules P e) {lo : Nat} (h : Seven P e lo) : Change P e lo := by
  intro Z Γ E σ W z y n d hi w c
  have a := dummySort r y
  have l : Blocks P (dummy e E :: Z) (W :: Γ) (lift σ) := by
    apply Blocks.more d w
    unfold dummy; rw [arrSub]; exact c
  obtain ⟨V, v, q⟩ := expose r z (checkSorted r y) d.supply
  have t := Tel.cons (Tel.cons z (NF.pi NF.sort (n.ren _)) a)
    ((checkNF e n).ren _) (Has.wk (checkSorted r y) a)
  have b : Blocks P (sh (check e E) :: dummy e E :: Z) (sh V :: W :: Γ)
      (lift (lift σ)) := by
    apply Blocks.more l (.wk v w)
    unfold sh
    rw [sub_ren_succ]
    exact .red (q.red.ren Nat.succ)
  obtain ⟨_, k⟩ := h t b (Nat.succ_le_succ (Nat.le.step hi)) (genericSeven r y)
  obtain ⟨_, _, _, x, _⟩ := Pair.appInv k
  have j := Thin.drop (valid (Has.start w)) x (m := five e) .refl
  rw [Thin.lower] at j
  exact ⟨_, j⟩

/-- Insert an unused e before g. The inverse substitution supplies
    e for that variable, preserving the younger g exactly. -/
theorem unpad (r : Rules P e) (y : R P Γ T (sort e))
    (x : HeadCall.CanType P (sh T :: sort e :: Γ) (five e)) :
    HeadCall.CanType P (T :: Γ) (five e) := by
  obtain ⟨_, u⟩ := x
  have m : MapTo P .only (sort e :: Γ) Γ (Tm.single (sort e)) := by
    refine ⟨valid y, ?_⟩
    intro i A g
    cases g with
    | zero => exact (valid y).sorts r.ax
    | succ h => rw [← inst, inst_ren_succ]; exact (valid y).vars h
  have t : R P Γ ((sh T).sub (Tm.single (sort e))) (sort e) := by
    rw [← inst, inst_ren_succ]; exact y
  have v := transport u (Regular.extend m t)
  rw [← inst, inst_ren_succ] at v
  exact ⟨_, v⟩

theorem anyLength (r : Rules P e) {lo : Nat} (h : Change P e lo) : Change P e 0 := by
  intro Z Γ E σ W z y n d _ w c
  suffices ∀ i : Nat, lo ≤ Γ.length + i → HeadCall.CanType P (W :: Γ) (five e) from
    this lo (Nat.le_add_left _ _)
  intro i
  induction i generalizing Z Γ E σ W with
  | zero => exact fun b => h z y n d b w c
  | succ i j =>
    intro b
    have t := (valid w).sorts r.ax
    have a := (valid y).sorts r.ax
    have g : Blocks P (sort e :: Z) (sort e :: Γ) (lift σ) :=
      .more d t (.red .refl)
    have v := Spines.convRen c Nat.succ
    unfold dummy at v
    rw [arrRen] at v
    apply unpad r w
    apply j (.cons z .sort a) (.wk y a) (n.ren _) g (Nat.zero_le _) (.wk w t)
    · unfold dummy; rw [sub_ren_succ]; exact v
    · simp; omega

/-- The first test in the representation argument follows even
    when the only preserved term is the fixed one under g. -/
theorem changeInstance (r : Rules P e) (h : Change P e 0) (z : Tel P Z)
    (y : R P Z E (sort e)) (n : NF E) (d : Blocks P Z Γ σ) :
    ∃ U s, Red (E.sub σ) U ∧ R P Γ U (sort s) := by
  obtain ⟨W, w, q⟩ := expose r z (dummySort r y) d.supply
  unfold dummy at q
  rw [arrSub] at q
  have t := h z y n d (Nat.zero_le _) w (.red q.red)
  obtain ⟨_, _, _, p, k, j⟩ := ContextForce.sortedBody
    (m := SortArgument.call e) r.ax ⟨_, .refl, t⟩
  obtain ⟨_, rfl, l⟩ := ContextForce.spine p
  cases l.fromSort
  have g := SortArgument.principal q k
  rw [inst_ren_succ] at g
  obtain ⟨_, u, v⟩ := strip d.supply.valid g j
  exact ⟨_, _, u, v⟩

theorem changeClosed (r : Rules P e) (h : Change P e 0) : ClosedSpecializes P e :=
  fun z y n d => changeInstance r h z y n (.base d)

theorem changeSmall (r : Rules P e) (h : Change P e 0) : SortArgument.Small P e := by
  intro Γ A b a I w i g
  obtain ⟨Z, E, σ, z, y, n, d, p⟩ := normalFactor r (changeClosed r h) i
  exact h z y n d (Nat.zero_le _) w (PairWitness.join e A (p.trans g.red)).symm

theorem changeCalls (r : Rules P e) (h : Change P e 0) : HeadCall.Test P :=
  SortArgument.calls r.toRules (changeSmall r h)
end FrontierResearch.NormalTelescope
