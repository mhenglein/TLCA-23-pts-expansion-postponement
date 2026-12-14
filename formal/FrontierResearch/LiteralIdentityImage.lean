import FrontierResearch.LiteralIdentityTyping

namespace FrontierResearch.LiteralIdentity
open Tm Regular Uniqueness
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q : S}
  {a m n f g A B T U b v : Tm S} {i : Nat}

variable {k l : Marks} {ρ : Nat → Nat} {σ τ : Nat → Tm S}

/-- An image can contract any chosen set of marked calls. A bare
    mark has already become I, but its binder is still in context. -/
inductive Image (e : S) : Marks → Tm S → Tm S → Prop
  | keep {k : Marks} {i : Nat} : k i = false → Image e k (var i) (var i)
  | mark {k : Marks} {i : Nat} : k i = true → Image e k (var i) (I e)
  | sort {k : Marks} {s : S} : Image e k (.sort s) (.sort s)
  | pi {k : Marks} {A C B D : Tm S} :
      Image e k A C → Image e (up k) B D → Image e k (.pi A B) (.pi C D)
  | lam {k : Marks} {A C b d : Tm S} :
      Image e k A C → Image e (up k) b d → Image e k (.lam A b) (.lam C d)
  | app {k : Marks} {f g a b : Tm S} :
      Image e k f g → Image e k a b → Image e k (.app f a) (.app g b)
  | skip {k : Marks} {i : Nat} {a b : Tm S} :
      k i = true → Image e k a b → Image e k (.app (.var i) a) b

theorem Image.rename (r : Image e k m n) (h : ∀ i, k i = l (ρ i)) :
    Image e l (m.ren ρ) (n.ren ρ) := by
  induction r generalizing l ρ with
  | keep y => exact .keep ((h _).symm.trans y)
  | mark y => exact .mark ((h _).symm.trans y)
  | sort => exact .sort
  | app _ _ i j => exact .app (i h) (j h)
  | skip y _ i => exact .skip ((h _).symm.trans y) (i h)
  | @pi k _ _ _ _ _ _ i j | @lam k _ _ _ _ _ _ i j =>
    have u : ∀ a, up k a = up l (under ρ a) := by
      rintro (_ | a)
      · rfl
      · exact h a
    first | exact .pi (i h) (j u) | exact .lam (i h) (j u)

theorem Image.sub (r : Image e k m n)
    (c : ∀ i, k i = true → ∃ j, σ i = var j ∧ l j = true)
    (a' : ∀ i, k i = false → Image e l (σ i) (τ i)) :
    Image e l (m.sub σ) (n.sub τ) := by
  induction r generalizing l σ τ with
  | keep y => exact a' _ y
  | mark y =>
    obtain ⟨_, eq, v⟩ := c _ y
    rw [Tm.sub, eq]; exact .mark v
  | sort => exact .sort
  | app _ _ i j => exact .app (i c a') (j c a')
  | skip y _ i =>
    obtain ⟨_, eq, v⟩ := c _ y
    rw [Tm.sub, Tm.sub, eq]; exact .skip v (i c a')
  | @pi k _ _ _ _ _ _ i j | @lam k _ _ _ _ _ _ i j =>
    have u : ∀ a, up k a = true → ∃ b, lift σ a = var b ∧ up l b = true := by
      rintro (_ | a) w
      · cases w
      · obtain ⟨b, q', v⟩ := c a w
        rw [lift, q']; exact ⟨b+1, rfl, v⟩
    have z : ∀ a, up k a = false → Image e (up l) (lift σ a) (lift τ a) := by
      rintro (_ | a) w
      · exact .keep rfl
      · exact (a' a w).rename (ρ := Nat.succ) (fun _ => rfl)
    first | exact .pi (i c a') (j u z) | exact .lam (i c a') (j u z)

theorem Image.inst (r : Image e (up k) m n) (z : Image e k a b) :
    Image e k (m.inst a) (n.inst b) := by
  apply r.sub
  · rintro (_ | i) y
    · cases y
    · exact ⟨_, rfl, y⟩
  · rintro (_ | i) y
    · exact z
    · exact .keep y

theorem Image.normal (r : Image e k m n) (h : NF n) :
    NF m ∧ erase e k m = n := by
  induction r with
  | keep y => exact ⟨.var, by simp [erase, y]⟩
  | mark y => exact ⟨.var, by simp [erase, y]⟩
  | sort => exact ⟨.sort, rfl⟩
  | pi _ _ i j =>
    cases h with
    | pi x y => exact ⟨.pi (i x).1 (j y).1, by rw [erase, (i x).2, (j y).2]⟩
  | lam _ _ i j =>
    cases h with
    | lam x y => exact ⟨.lam (i x).1 (j y).1, by rw [erase, (i x).2, (j y).2]⟩
  | @app k f g a b z _ i j =>
    cases h with
    | app x y l =>
      have no : NonLam f := by intro A b eq; subst f; cases z; exact l rfl
      have w : hit k f ≠ true := by
        intro h'
        obtain ⟨_, rfl, t⟩ := hitVar h'
        cases z with
        | keep u => simp [u] at t
        | mark => exact l rfl
      exact ⟨.app (i x).1 (j y).1 no, by rw [erase, if_neg w, (i x).2, (j y).2]⟩
  | skip y _ i =>
    exact ⟨.app .var (i h).1 (by intro _ _ u; cases u), by simp [erase, hit, y, (i h).2]⟩

end FrontierResearch.LiteralIdentity
