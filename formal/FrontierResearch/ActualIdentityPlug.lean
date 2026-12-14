import FrontierResearch.ActualIdentitySpine

namespace FrontierResearch.ActualIdentity
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules Tel Supply prod feed closed closedRen closeProd wrap lifted)
open SingleChange (tag)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e : S} {T m A I f g E : Tm S}
  {σ : Nat → Tm S} {i : Nat} {q : Tm S} {τ : Nat → Tm S}

theorem keep (Γ : List (Tm S)) (τ : Nat → Tm S) (k : i < Γ.length) :
    lifted Γ τ i = var i := by
  induction Γ generalizing i with
  | nil => cases k
  | cons _ _ j =>
    cases i with
    | zero => rfl
    | succ i => rw [lifted, lift, j (Nat.lt_of_succ_lt_succ k)]; rfl

theorem past (Γ : List (Tm S)) (b : R P [] q T) :
    lifted Γ (lift (Tm.single q)) (Γ.length + 1) = q := by
  induction Γ with
  | nil => exact closedRen b _
  | cons _ _ j => rw [List.length_cons, lifted, lift, j, closedRen b]

theorem bound (x : R P Γ m T) (τ : Nat → Tm S) :
    m.sub (lifted Γ τ) = m :=
  (NormalTelescope.scope x _ var (fun _ h => keep _ _ h)).trans (sub_id m)

theorem prodSub (v : Valid P .only Γ) (τ : Nat → Tm S) (m : Tm S) :
    (prod Γ m).sub τ = prod Γ (m.sub (lifted Γ τ)) := by
  induction Γ generalizing m with
  | nil => rfl
  | cons A Γ j =>
    obtain ⟨_, g⟩ := ProductHead.previous (v.vars .zero)
    rw [prod, j (valid g), sub, bound g, prod, lifted]

theorem feedBound (a : Supply P Z Γ σ) (f : Tm S) (τ : Nat → Tm S) :
    (feed Z σ f).sub (lifted Γ τ) = feed Z σ (f.sub (lifted Γ τ)) := by
  induction Z generalizing σ with
  | nil => rfl
  | cons _ _ j =>
    obtain ⟨_, y, _⟩ := a.get .zero
    rw [feed, sub, j a.older, bound y, feed]

theorem tagSub (τ : Nat → Tm S) :
    (tag e I m).sub τ = tag e (I.sub τ) (m.sub τ) := by
  simp only [tag, sub, NormalTelescope.checkSub, sh, sub_ren_succ, wrap, lift]

def inside (e : S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) (E f : Tm S) :=
  tag e ((copy Z E).sub σ) (useAt Z Γ σ f)

def body (e : S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) (E f : Tm S) :=
  pi (prod Z E) (prod Γ (inside e Z Γ σ E f))

theorem plug (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e))
    (d : Supply P Z Γ σ) (b : R P [] q T) :
    (body e Z Γ σ E (hvar Γ)).inst q = body e Z Γ σ E q := by
  have a := instanceSorted r z x d
  have y := closeProd r z x
  unfold body inst inside useAt hvar uvar
  rw [sub, closed y, prodSub d.valid, tagSub, bound a, feedBound d, sub, sub, sub, past Γ b]
  have u : lifted Γ (lift (Tm.single q)) Γ.length = var Γ.length := by
    clear d a
    induction Γ with
    | nil => rfl
    | cons _ _ j => rw [List.length_cons, lifted, lift, j]; rfl
  rw [u]

end FrontierResearch.ActualIdentity
