import FrontierResearch.NormalTelescopeRepresentation

namespace FrontierResearch.NormalTelescope
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}
open NormalReturn (arr arrRen)
variable {w v u : Params P} {ψ : Nat → Nat}
variable {M N F G : Tm S} {o : S}

def emptyParams (P : Spec S) : Params P where
  ctx := []
  sub := var
  tel := .nil
  args := ⟨Tel.valid .nil, fun _ _ => .var, fun x => by cases x⟩

theorem context (r : Rules P e) (test : ClosedSpecializes P e) (z : Valid P .only Γ) :
    ∃ w Δ, Locals (P := P) w Γ Δ := by
  induction Γ with
  | nil => exact ⟨emptyParams P, [], .nil⟩
  | cons _ _ i =>
    obtain ⟨_, a⟩ := ProductHead.previous (z.vars .zero)
    obtain ⟨w, Δ, d⟩ := i (valid a)
    obtain ⟨v, ρ, X, h, x⟩ := Represents.atSort (represent r test (Subject.sound a)) d
    exact ⟨_, _, (d.moveTo h).more x⟩

theorem Locals.supply (d : Locals w Γ Δ) (z : Valid P .only Γ) :
    Supply P (Δ ++ w.ctx) Γ (lifted Δ w.sub) := by
  induction d with
  | nil => exact w.args
  | @cons Γ Δ A X s d _ _ p i =>
    obtain ⟨_, a⟩ := ProductHead.previous (z.vars .zero)
    have y := i (valid a)
    rw [List.cons_append, lifted]
    refine ⟨z, ?_, ?_⟩
    · rintro (_ | i) h
      · exact .var
      · exact (y.nf i (Nat.lt_of_succ_lt_succ h)).ren _
    · intro j T g
      cases g with
      | zero => rw [sub_ren_succ]; exact ⟨_, .start a, .symm (.red (p.ren Nat.succ))⟩
      | succ h =>
        obtain ⟨_, u, c⟩ := y.get h
        rw [sub_ren_succ]
        exact ⟨_, .wk u a, Spines.convRen c Nat.succ⟩

/-- Factor a sorting in the original open context. The specialized
    representative reduces to the given subject in that context. -/
theorem factor (r : Rules P e) (test : ClosedSpecializes P e) (i : R P Γ T (sort s)) :
    ∃ Z E σ, Tel P Z ∧ R P Z E (sort s) ∧ NF E ∧ Supply P Z Γ σ ∧ Red (E.sub σ) T := by
  obtain ⟨w, Δ, d⟩ := context r test (valid i)
  obtain ⟨v, ρ, X, h, x⟩ := Represents.atSort (represent r test (Subject.sound i)) d
  have l := d.moveTo h
  exact ⟨_, _, _, l.tel, x.typed, x.nf, l.supply (valid i), x.red⟩

theorem small (r : Rules P e) (test : Family P e) : SortArgument.Small P e := by
  intro Γ A b a I w i y
  have v := SortArgument.applyAtSort r.toRules w (PairWitness.root _ _ _ _).red
  unfold PairWitness.up at v
  rw [inst_ren_succ] at v
  obtain ⟨Z, E, σ, z, u, n, d, p⟩ := factor r (specializes r test) i
  have c := (p.trans y.red).ren Nat.succ
  rw [ren_sub] at c
  exact wrapTyped test z u n (d.up w) v (.app .var .sort (by intro _ _ eq; cases eq))
    (.symm (.red c)) (.inr ⟨Γ, A, b, a, I, rfl, w, i, y, by
      have t := p.ren Nat.succ
      rw [ren_sub] at t
      exact t, rfl⟩)

theorem calls (r : Rules P e) (test : Family P e) : HeadCall.Test P :=
  SortArgument.calls r.toRules (small r test)

end FrontierResearch.NormalTelescope
