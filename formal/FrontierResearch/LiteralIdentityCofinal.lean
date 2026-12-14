import FrontierResearch.LiteralIdentityLift

namespace FrontierResearch.LiteralIdentity
open Tm Regular Uniqueness
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q : S}
  {a m n f g A B T U b v : Tm S} {i : Nat}

open LambdaInput (Cofinal)
variable {k : Marks} {σ : Nat → Tm S}

def singleMark : Marks
  | 0 => true
  | _+1 => false

theorem singleTyped (e : S) (Γ : List (Tm S)) :
    Typed e (F e :: Γ) singleMark := by
  rintro (_ | i) h
  · exact .zero
  · cases h

theorem plain (e : S) (m : Tm S) : erase e (fun _ => false) m = m := by
  have eq : up (fun _ => false) = fun _ => false := by funext i; cases i <;> rfl
  induction m with
  | var => rfl
  | sort => rfl
  | lam _ _ i j | pi _ _ i j => simp only [erase, eq, i, j]
  | app f a i j =>
    have h : hit (fun _ => false) f = false := by cases f <;> rfl
    simp [erase, i, j, h]

theorem unchanged (e : S) (Γ : List (Tm S)) :
    contexts e singleMark (F e :: Γ) = F e :: Γ := by
  have h : contexts e (fun _ => false) Γ = Γ := by
    induction Γ with
    | nil => rfl
    | cons a Γ i =>
      change erase e (fun _ => false) a :: contexts e (fun _ => false) Γ = _
      rw [i, plain]
  change F e :: contexts e (fun _ => false) Γ = _
  rw [h]

theorem replace (m : Tm S) (c : ∀ i, Image e k (var i) (σ i)) :
    Image e k m (m.sub σ) := by
  induction m generalizing k σ with
  | var i => exact c i
  | sort => exact .sort
  | app _ _ i j => exact .app (i c) (j c)
  | lam _ _ i j | pi _ _ i j =>
    have u : ∀ n, Image e (up k) (var n) (lift σ n) := by
      rintro (_ | a)
      · exact .keep rfl
      · exact (c a).rename (ρ := Nat.succ) (fun _ => rfl)
    first | exact .pi (i c) (j u) | exact .lam (i c) (j u)

theorem initial (e : S) (B : Tm S) :
    Image e singleMark B ((B.inst (I e)).ren Nat.succ) := by
  rw [inst, ren_sub]
  apply replace
  rintro (_ | i)
  · exact .mark rfl
  · exact .keep rfl

theorem Image.finish (h : Image e k m n) : Red n (erase e k m) := by
  induction h with
  | keep y | mark y => simp [erase, y]; exact .refl
  | sort => exact .refl
  | pi _ _ i j => exact .pi i j
  | lam _ _ i j => exact .lam i j
  | app _ _ i j => exact (Red.app i j).trans (contract _ _ _ _)
  | skip y _ i => simp only [erase, hit, y, if_true]; exact i

theorem product (h : Cofinal P Γ (pi (F e) B)) (r : Red B m) :
    ∃ W s, Red m W ∧ R P (F e :: Γ) W (sort s) := by
  obtain ⟨_, _, t, v⟩ := h (.pi .refl r)
  obtain ⟨_, _, rfl, d, f'⟩ := t.pi_inv
  cases (NF.pi NF.sort NF.sort).frozen d
  obtain ⟨_, u⟩ := codomain v
  exact ⟨_, _, f', u⟩

/-- The full result does not require a normal form, or even that the
    product itself has an R sort before a first reduction. -/
theorem cofinal (a' : R P Γ (I e) A) (c : Cofinal P Γ (pi A B)) :
    Cofinal P Γ (B.inst (I e)) := by
  obtain ⟨rfl, z⟩ := identity a'
  obtain ⟨b, _, r, y⟩ := product c .refl
  apply LambdaInput.Cofinal.back (T := b.inst (I e)) _ (r.sub (single _))
  intro V g
  obtain ⟨M, w, u⟩ := (initial e b).liftRed (singleTyped e Γ) (Subject.sound y) (g.ren _)
  obtain ⟨W, s, d, x⟩ := product c (r.trans w)
  have raw := u.finish.trans (reduce e singleMark d)
  have x' := typed z (singleTyped e Γ) x
  rw [unchanged] at x'
  have v := Thin.drop (valid a') x' raw
  have rr := raw.ren Nat.pred
  rw [Thin.lower] at rr
  exact ⟨_, s, rr, v⟩

theorem normal (a' : R P Γ (I e) A) (c : Cofinal P Γ (pi A B))
    (r : Red (B.inst (I e)) n) (h : NF n) : ∃ s, R P Γ n (sort s) := by
  obtain ⟨_, _, d, v⟩ := cofinal a' c r
  cases h.frozen d
  exact ⟨_, v⟩

end FrontierResearch.LiteralIdentity
