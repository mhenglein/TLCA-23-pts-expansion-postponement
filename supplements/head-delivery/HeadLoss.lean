import HeadClosure

/-! At a failure there must always be a nonnormalizing component
of a binder, visible through application nodes alone. -/
namespace FrontierResearch.HeadDelivery
open Tm Regular
open ExtraArgument.Fixed (NF NonLam Passive)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B C X Y T U V m b n f a : Tm S} {i j : Nat} {s t : S}
  {σ τ : Nat → Tm S} {ρ κ : Nat → Nat}

open NormalTelescope
open NormalReturn (arr arrRen)
open ContextStep (sh)
open TwinStream (Head)
variable {e p q o : S} {Z : List (Tm S)} {w v w' : Params P}
  {M N F L Q K : Tm S}

open NeutralReflect (Built Tree advanceProd)
open PrincipalSupply (WN)
open TwoActual (Six)
open Delay (advance)
open ClosedReturn (Lost)
variable {k lo : Nat}

def Surface (m : Tm S) := ∃ n, Red m n ∧ Tree n

inductive BadLeaf : Tm S → Prop where
  | lam {A b : Tm S} : (¬ WN A ∨ ¬ WN b) → BadLeaf (.lam A b)
  | pi {A B : Tm S} : (¬ WN A ∨ ¬ WN B) → BadLeaf (.pi A B)
  | left {f a : Tm S} : BadLeaf f → BadLeaf (app f a)
  | right {f a : Tm S} : BadLeaf a → BadLeaf (app f a)

theorem leafOrSurface (m : Tm S) : BadLeaf m ∨ Surface m := by
  induction m with
  | var => exact .inr ⟨_, .refl, .nf .var⟩
  | sort => exact .inr ⟨_, .refl, .nf .sort⟩
  | app _ _ i j =>
    rcases i with x | ⟨_, k, f⟩
    · exact .inl (.left x)
    rcases j with y | ⟨_, l, a⟩
    · exact .inl (.right y)
    exact .inr ⟨_, .app k l, .app f a⟩
  | lam A b =>
    by_cases i : WN A
    · by_cases j : WN b
      · obtain ⟨_, k, x⟩ := i
        obtain ⟨_, l, y⟩ := j
        exact .inr ⟨_, .lam k l, .nf (.lam x y)⟩
      · exact .inl (.lam (.inr j))
    · exact .inl (.lam (.inl i))
  | pi A B =>
    by_cases i : WN A
    · by_cases j : WN B
      · obtain ⟨_, k, x⟩ := i
        obtain ⟨_, l, y⟩ := j
        exact .inr ⟨_, .pi k l, .nf (.pi x y)⟩
      · exact .inl (.pi (.inr j))
    · exact .inl (.pi (.inl i))

theorem persistent (h : ¬ Surface m) : ∀ ⦃n⦄, Red m n → BadLeaf n := by
  intro n p
  rcases leafOrSurface n with l | ⟨_, k, v⟩
  · exact l
  · exact False.elim (h ⟨_, p.trans k, v⟩)

theorem restore (r : Rules P e) (test : ClosedSpecializes P e) (b : Built P Γ)
    (h : Surface m) (d : D P Γ m (sort s)) :
    ∃ n, Red m n ∧ R P Γ n (sort s) ∧ NeutralReflect.Generated P Γ n := by
  obtain ⟨_, j, n⟩ := h
  have w := Subject.reduction d j
  exact ⟨_, j, NeutralReflect.treeExact r test b n .sort w, treeGenerated r test (b.covered r test) n w⟩

def Hard (Δ : List (Tm S)) (σ : Nat → Tm S) (k : Nat) :=
  ∃ Ξ A Γ, Δ = Ξ ++ A :: Γ ∧ ¬ Surface (advance k (A.sub (lifted Γ σ)))

theorem hardOrRepair (r : Rules P e) (test : ClosedSpecializes P e)
    (d : D P [] (advance k ((prod Δ B).sub σ)) (sort s))
    (u : ∀ {Γ t}, Built P Γ → D P Γ (advance k (B.sub (lifted Δ σ))) (sort t) →
      ∃ V, Red (advance k (B.sub (lifted Δ σ))) V ∧ R P Γ V (sort t)) :
    Hard Δ σ k ∨ ∃ V, Red (advance k ((prod Δ B).sub σ)) V ∧ R P [] V (sort s) := by
  induction Δ generalizing B with
  | nil => exact .inr (u .nil d)
  | cons A Δ ih =>
    by_cases can : Surface (advance k (A.sub (lifted Δ σ)))
    · have tail : ∀ {Γ t}, Built P Γ → D P Γ (advance k ((pi A B).sub (lifted Δ σ))) (sort t) →
          ∃ V, Red (advance k ((pi A B).sub (lifted Δ σ))) V ∧ R P Γ V (sort t) := by
        rw [sub, advanceProd]
        intro Γ t b l
        cases Uniqueness.view l with
        | prod x y rule eq =>
          obtain ⟨_, j, h, n⟩ := restore r test b can x
          obtain ⟨_, m, g⟩ := u (.cons b h n) (Subject.narrow (.cons .same j h) y)
          cases Uniqueness.sortEq eq
          exact ⟨_, .pi j m, .prod h g rule⟩
      rcases ih d tail with ⟨Ξ, X, Y, rfl, v⟩ | ok
      · exact .inl ⟨A :: Ξ, X, Y, rfl, v⟩
      · exact .inr ok
    · exact .inl ⟨[], _, _, rfl, can⟩

theorem suffix (r : Rules P e) (six : Six P e lo) (z : Tel P Z)
    (v : Supply P Z [] σ) (l : 2 ≤ Δ.length)
    (t : R P Z (prod Δ (seven e)) (sort e))
    (j : Lost P [] (advance k (ClosedReturn.test e (prod Z (sort e))
      (lam (prod Z (sort e)) (ClosedReturn.run Z σ))
      (NormalTelescope.abs Z (prod Δ (seven e)))))) : Hard Δ σ k := by
  have n : (seven e).sub (lifted Δ σ) = seven e := by
    match Δ with
    | [] | [_] => simp at l
    | _ :: _ :: _ => rfl
  have d := transport (Subject.sound t) (v.ordinary z)
  have u := Subject.reduction d (Budget.later (Nat.zero_le k) _)
  have test : ClosedSpecializes P e := (TwoActual.sixth r lo).mpr six
  refine (hardOrRepair r test (Δ := Δ) (B := seven e) u ?_).resolve_right ?_
  · rw [n, (sevenNF e).frozen (Budget.later (Nat.zero_le k) (seven e))]
    intro Γ s b g
    exact ⟨_, .refl, ((b.covered r test).answer r test (sevenNF e) g).sort⟩
  · rintro ⟨_, p, y⟩
    have q := (ClosedReturn.reveal e (prod Z (sort e)) _ _).trans (ClosedReturn.runRed r z t σ)
    exact j ((Budget.mapRed k q).trans p) e y

theorem Hard.fixed (h : Hard Δ σ k) :
    ∃ Ξ A Γ, Δ = Ξ ++ A :: Γ ∧
      ∀ ⦃V⦄, Red (advance k (A.sub (lifted Γ σ))) V → BadLeaf V := by
  obtain ⟨_, _, _, rfl, b⟩ := h
  exact ⟨_, _, _, rfl, persistent b⟩

end FrontierResearch.HeadDelivery
