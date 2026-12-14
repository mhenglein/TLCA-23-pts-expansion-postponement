import FrontierResearch.ClosedReturn

namespace FrontierResearch.ClosedReturn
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

open NormalTelescope (closeProd closeAbs closedRen beta feedSub)

/-- A single closed redex. Both lambdas, the domain and the assigned
    arrow are normal. No assumption of a normal reduct after contraction. -/
def Redex (P : Spec S) (e : S) :=
  ∀ {L b A c}, R P [] L (sort e) → R P [] (lam A c) L → NF L → NF (lam A c) →
    R P [] (lam L b) (arr L (sort e)) → NF (lam L b) →
    Cofinal P [] (app (lam L b) (lam A c))

theorem ofEP (h : EP P) : Redex P e := by
  intro L b A c _ u _ _ f _ V r
  have x : R P [] (app (lam L b) (lam A c)) (sort e) := .app (B := sort e) f u
  have z := Subject.reduction (Subject.sound x) r
  exact ⟨_, _, .refl, Repair.exactSort (Repair.drop (h _ _ _ z))⟩

def run (Z : List (Tm S)) (σ : Nat → Tm S) := feed Z (fun i => sh (σ i)) (var 0)

theorem runInst (Z : List (Tm S)) (σ : Nat → Tm S) (f : Tm S) :
    (run Z σ).inst f = feed Z σ f := by
  unfold run inst
  rw [feedSub]
  have h : (fun i => (sh (σ i)).sub (Tm.single f)) = σ :=
    funext fun _ => inst_ren_succ _ _
  rw [h]
  rfl

theorem runTyped (r : Rules P e) (z : Tel P Z) (d : Supply P Z [] σ) :
    R P [] (lam (prod Z (sort e)) (run Z σ)) (arr (prod Z (sort e)) (sort e)) ∧
    NF (lam (prod Z (sort e)) (run Z σ)) := by
  have hc := closeProd r z (z.valid.sorts r.ax)
  have j := Has.start hc
  rw [closedRen hc] at j
  have x := (d.up hc).use hc j
  exact ⟨.abs x (.prod hc ((valid j).sorts r.ax) (r.rule _)),
    .lam (z.normalProd .sort) ((d.up hc).neutral 0).1⟩

theorem runRed (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) (σ : Nat → Tm S) :
    Red (app (lam (prod Z (sort e)) (run Z σ)) (NormalTelescope.abs Z E)) (E.sub σ) := by
  have w := closeAbs r z x (z.valid.sorts r.ax)
  have t := beta Z σ E
  rw [NormalTelescope.closed w] at t
  exact .trans .beta (by rw [runInst]; exact t)

theorem absLam (t : 0 < Z.length) (m : Tm S) : ∃ A c, NormalTelescope.abs Z m = lam A c := by
  induction Z generalizing m with
  | nil => cases t
  | cons A Z j =>
    cases Z with
    | nil => exact ⟨_, _, rfl⟩
    | cons _ _ => exact j (Nat.zero_lt_succ _) _

theorem fromRedex (r : Rules P e) (h : Redex P e) : Closed P e := by
  intro Z E σ z x n d
  by_cases t : 0 < Z.length
  · obtain ⟨u, v⟩ := runTyped r z d
    have y := closeAbs r z x (z.valid.sorts r.ax)
    have k := z.normalAbs n
    have j := runRed r z x σ
    obtain ⟨_, _, f⟩ := absLam t E
    rw [f] at y k j
    exact (h (closeProd r z (z.valid.sorts r.ax)) y (z.normalProd .sort) k u v).red j
  · cases Z with
    | cons => exact (t (Nat.zero_lt_succ _)).elim
    | nil =>
      rw [NormalTelescope.closed x]
      intro T p
      cases n.frozen p
      exact ⟨_, _, .refl, x⟩

theorem universalRedex : (∀ (I : Type u) (H : Spec I), EP H) ↔ Redex system none :=
  ⟨fun h => ofEP (NormalTelescope.systemEP h), fun h =>
    universal.mpr (fromRedex NormalTelescope.rules h)⟩

theorem singleRedex : EP Delay.P ↔ Redex Delay.P () :=
  ⟨ofEP, fun h => single.mpr (fromRedex NormalTelescope.starRules h)⟩


end FrontierResearch.ClosedReturn
