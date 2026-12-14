import FrontierResearch.NormalTelescopeCriterion

namespace FrontierResearch.NormalTelescope
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}
open NormalReturn (arr arrRen)

/-- Closed normal actuals for the oldest parameters, followed by
    local variables in order. Their declarations may differ by conversion. -/
inductive Blocks (P : Spec S) : List (Tm S) → List (Tm S) → (Nat → Tm S) → Prop where
  | base {Z : List (Tm S)} {σ : Nat → Tm S} : Supply P Z [] σ → Blocks P Z [] σ
  | more {Z Γ : List (Tm S)} {σ : Nat → Tm S} {X A : Tm S} {s : S} : Blocks P Z Γ σ → R P Γ A (sort s) →
      Conv A (X.sub σ) → Blocks P (X :: Z) (A :: Γ) (lift σ)

theorem Blocks.supply (h : Blocks P Z Γ σ) : Supply P Z Γ σ := by
  induction h with
  | base d => exact d
  | more _ a c d =>
    refine ⟨d.valid.extend a, ?_, ?_⟩
    · rintro (_ | i) l
      · exact .var
      · exact (d.nf i (Nat.lt_of_succ_lt_succ l)).ren _
    · intro i U l
      cases l with
      | zero => rw [sub_ren_succ]; exact ⟨_, .start a, Spines.convRen c Nat.succ⟩
      | succ h =>
        obtain ⟨_, u, v⟩ := d.get h
        rw [sub_ren_succ]
        exact ⟨_, .wk u a, Spines.convRen v Nat.succ⟩

theorem Locals.blocks {w : Params P} (d : Locals w Γ Δ) (z : Valid P .only Γ) :
    Blocks P (Δ ++ w.ctx) Γ (lifted Δ w.sub) := by
  induction d with
  | nil => exact .base w.args
  | cons _ _ _ p i =>
    obtain ⟨_, a⟩ := ProductHead.previous (z.vars .zero)
    exact .more (i (valid a)) a (.symm (.red p))

theorem normalFactor (r : Rules P e) (test : ClosedSpecializes P e)
    (i : R P Γ T (sort s)) :
    ∃ Z E σ, Tel P Z ∧ R P Z E (sort s) ∧ NF E ∧ Blocks P Z Γ σ ∧ Red (E.sub σ) T := by
  obtain ⟨w, Δ, d⟩ := context r test (valid i)
  obtain ⟨v, ρ, X, h, x⟩ := Represents.atSort (represent r test (Subject.sound i)) d
  have l := d.moveTo h
  exact ⟨_, _, _, l.tel, x.typed, x.nf, l.blocks (valid i), x.red⟩

/-- Convertible assignments can be made exact by ordinary conversion.
    The target sortings come from the older declarations. -/
theorem Supply.ordinary (d : Supply P Z Γ σ) (z : Tel P Z) : MapTo P .ordinary Z Γ σ := by
  induction z generalizing σ with
  | nil =>
    refine ⟨?_, fun g => by cases g⟩
    exact ⟨fun a => Subject.sound (d.valid.sorts a), fun g => Subject.sound (d.valid.vars g)⟩
  | cons _ _ x j =>
    have p := j d.older
    refine ⟨p.valid, ?_⟩
    intro i A l
    cases l with
    | zero =>
      obtain ⟨_, u, c⟩ := d.get .zero
      rw [sub_ren] at c ⊢
      exact .conv rfl (Subject.sound u) (transport (Subject.sound x) p) c
    | succ h =>
      rw [sub_ren]; exact p.vars h

def Specializes (P : Spec S) (e : S) :=
  ∀ {Z Γ E σ}, Tel P Z → R P Z E (sort e) → NF E → Supply P Z Γ σ →
    ∃ U s, Red (E.sub σ) U ∧ R P Γ U (sort s)

theorem ordinaryInstance (h : EP P) : Specializes P e := by
  intro Z Γ E σ z y _ d
  have v : D P Γ (E.sub σ) (sort e) := transport (Subject.sound y) (d.ordinary z)
  exact ⟨_, e, .refl, Repair.exactSort (Repair.drop (h _ _ _ v))⟩
end FrontierResearch.NormalTelescope
