import FrontierResearch.LocalBodiesCheck
import FrontierResearch.LocalBodiesReflection
import FrontierResearch.ExtraArgument.Fixed.Normal

namespace FrontierResearch.LocalBodies
open Tm Regular Uniqueness FinitePlan RequestSupport
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m A B T U a b f C : Tm S} {k n lo i : Nat} {p q t : S}

open ExtraArgument.Fixed (NF)
open SortArgument (nonApp)
variable {j : Nat} {ρ τ : Nat → Nat}

/-- Normality concerns binder domains, including those of products.
    There is no condition on the declarations in the initial context. -/
def Domains : Tm S → Prop
  | var _ | sort _ => True
  | app f a => Domains f ∧ Domains a
  | pi A b | lam A b => NF A ∧ Domains A ∧ Domains b

/-- Check a local variable in the actual context, even after inserting
    an arbitrary list of newer declarations. -/
def Local (Γ : List (Tm S)) (j i : Nat) :=
  ∀ Ξ : List (Tm S), Check (Ξ ++ Γ) (j + Ξ.length) true (var (i + Ξ.length))

/-- Agreement isolates the local variables that can occur. External
    variables preserve both the prefix and its strict predecessor. -/
structure Fits (Γ : List (Tm S)) (k j : Nat) (ρ τ : Nat → Nat) : Prop where
  old : ∀ i, k ≤ i → j ≤ ρ i
  older : ∀ i, k < i → j < ρ i
  young : ∀ i, i < k → ρ i = τ i → Local Γ j (ρ i)

theorem Fits.shift (f : Fits Γ k j ρ τ) (Ξ : List (Tm S)) :
    Fits (Ξ ++ Γ) k (j + Ξ.length) (fun i => ρ i + Ξ.length)
      (fun i => τ i + Ξ.length) where
  old i h := Nat.add_le_add_right (f.old i h) _
  older i h := Nat.add_lt_add_right (f.older i h) _
  young i h a := by
    intro Δ
    simpa only [List.append_assoc, List.length_append, Nat.add_assoc, Nat.add_comm Δ.length]
      using f.young i h (Nat.add_right_cancel a) (Δ ++ Ξ)

theorem Fits.next (f : Fits Γ k j ρ τ) (x : Local (A :: Γ) (j+1) 0) :
    Fits (A :: Γ) (k+1) (j+1) (under ρ) (under τ) where
  old i h := by
    cases i with
    | zero => omega
    | succ i => exact Nat.succ_le_succ (f.old i (Nat.le_of_succ_le_succ h))
  older i h := by
    cases i with
    | zero => omega
    | succ i => exact Nat.succ_lt_succ (f.older i (Nat.lt_of_succ_lt_succ h))
  young i h a := by
    cases i with
    | zero => exact x
    | succ i => exact (f.shift [A]).young i (Nat.lt_of_succ_lt_succ h) a

theorem Fits.call (f : Fits Γ k j ρ τ) (h : Call k m) : Call j (m.ren ρ) := by
  induction h with
  | head a => exact .head (f.old _ a)
  | arg _ d ih =>
    obtain ⟨_, r, o⟩ := d
    refine .arg ih ⟨_, r.ren ρ, ?_⟩
    intro σ χ g
    rw [ren_ren, ren_ren]
    exact o (fun i a => g _ (f.older i a))

theorem lookupShift (l : Lookup Γ i T) (Ξ : List (Tm S)) :
    Lookup (Ξ ++ Γ) (i + Ξ.length) (T.ren (fun z => z + Ξ.length)) := by
  induction Ξ with
  | nil =>
    change Lookup Γ i (T.ren id)
    rwa [Spines.renId]
  | cons B _ ih =>
    have a := Lookup.succ (X := B) ih
    rw [ren_ren] at a
    exact a

theorem Fits.bind (f : Fits Γ k j ρ τ) (a : NF A)
    (ih : ∀ {Δ : List (Tm S)} {u σ χ}, Fits Δ k u σ χ → A.ren σ = A.ren χ →
      Check Δ u false (A.ren σ)) (x : A.ren ρ = A.ren τ) :
    Fits (A.ren ρ :: Γ) (k+1) (j+1) (under ρ) (under τ) := by
  apply f.next
  intro Ξ
  have l := lookupShift (Lookup.zero (A := A.ren ρ) (Ξ := Γ)) Ξ
  rw [ren_ren, ren_ren] at l
  refine .trace .var (.head l) id (fun _ _ => .refl) ?_
  intro V r
  rw [(a.ren _).frozen r]
  have g := ih (f.shift (Ξ ++ [A.ren ρ])) (by
    have u := congrArg (fun t : Tm S => t.ren (fun z => z + (Ξ ++ [A.ren ρ]).length)) x
    simp only [ren_ren] at u
    exact u)
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
    List.length_cons, List.length_nil, Nat.zero_add, Nat.add_assoc, Nat.add_comm Ξ.length] at g ⊢
  simp only [id_eq, ← Nat.add_assoc] at g ⊢
  exact g

theorem certify (p : Pass k m) (d : Domains m) (e : Fits Γ k j ρ τ)
    (x : m.ren ρ = m.ren τ) :
    Check Γ j false (m.ren ρ) ∧
    (nonApp m ∨ Call k m → Check Γ j true (m.ren ρ)) := by
  induction m generalizing Γ k j ρ τ with
  | var i =>
    refine ⟨.var, fun _ => ?_⟩
    by_cases h : k ≤ i
    · exact .external .var (.head (e.old _ h))
    · exact e.young i (Nat.lt_of_not_ge h) (Tm.var.inj x) []
  | sort => exact ⟨.sort, fun _ => .sort⟩
  | app f a i z =>
    obtain ⟨l, r⟩ := Tm.app.inj x
    have g := Check.app (i p.1 d.1 e l).1 (z p.2 d.2 e r).1
    refine ⟨g, ?_⟩
    rintro (bad | h)
    · cases bad
    · exact .external g (e.call h)
  | pi A b i z =>
    obtain ⟨l, r⟩ := Tm.pi.inj x
    have f := e.bind d.1 (fun e' a => (i p.1 d.2.1 e' a).1) l
    have u := (i p.1 d.2.1 e l).1
    have w := (z p.2 d.2.2 f r).1
    exact ⟨.pi u w, fun _ => .pi u w⟩
  | lam A b i z =>
    obtain ⟨l, r⟩ := Tm.lam.inj x
    have f := e.bind d.1 (fun e' a => (i p.1 d.2.1 e' a).1) l
    have u := (i p.1 d.2.1 e l).1
    have w := (z p.2.1 d.2.2 f r).2 p.2.2
    exact ⟨.lam u w, fun _ => .nested (fun _ g => (d.1.ren ρ).frozen g ▸ u)
      (fun _ g => (d.1.ren ρ).frozen g ▸ w)⟩

theorem normalDomains (o : Old k m) (p : Pass k m) (d : Domains m) :
    Check Γ k false m := by
  let τ := fun i => if i < k then i + 1 else i
  have e : Fits Γ k k id τ := by
    refine ⟨fun _ h => h, fun _ h => h, ?_⟩
    intro i h a
    simp [τ, h] at a
  have h := (certify p d e (o (fun i g => by simp [τ, Nat.not_lt.mpr g]))).1
  rwa [Spines.renId] at h

theorem obstruction (bad : ¬ EP P) (lo : Nat) :
    ∃ x k, Cone (Miss P) x ∧ lo < x.ctx.length ∧ k ≤ x.ctx.length ∧ Old k x.term ∧
      ∀ ⦃v⦄, Red x.term v → Domains v → ¬ Pass k v := by
  obtain ⟨x, k, c, b', l, o, h⟩ := arbitrary bad lo
  exact ⟨x, k, c, b', l, o, fun _ r d p => h r (normalDomains (o.red r) p d)⟩

end FrontierResearch.LocalBodies
