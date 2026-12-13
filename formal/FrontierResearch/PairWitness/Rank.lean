import FrontierResearch.PairWitness.Terminal

namespace FrontierResearch.PairWitness.Rank
open Tm Regular Uniqueness Spines
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {i j n : Nat}
  {m X Y L M T : Tm S}

/-- A visit allows full compatible reduction before taking the domain.
    Index 0 denotes y itself. Every other head denotes a variable in Γ. -/
def Visit (i : Nat) (L X m : Tm S) :=
  Red m (pi X (app (var i) (lam L (var 1))))

private theorem dom (c : Conv X Y) (B : Tm S) : Conv (pi X B) (pi Y B) := by
  obtain ⟨_, a, b⟩ := c.join
  exact (Conv.red (.pi a .refl)).trans (.symm (.red (.pi b .refl)))

private theorem info (d : D P Γ m T) (h : Visit i L X m) :
    (∃ s, D P Γ X (sort s)) ∧
    ∃ U B, Lookup (X :: Γ) i U ∧ Conv U (pi (pi L (up (up X))) B) := by
  cases view (Subject.reduction d h) with
  | prod x b _ _ =>
    refine ⟨⟨_, x⟩, ?_⟩
    cases view b with
    | app f a _ =>
      cases view f with
      | varAt u c =>
        cases view a with
        | abs y _ t =>
          cases view y with
          | varAt l p =>
            cases lookupEq l (.succ .zero)
            exact ⟨_, _, u, c.trans (dom (t.symm.trans (piCod _ p.symm)) _)⟩

private theorem fixed (l : Lookup Γ i T) {ρ τ : Nat → Nat}
    (a : ∀ n, i < n → ρ n = τ n) : T.ren ρ = T.ren τ := by
  induction l generalizing ρ τ with
  | zero =>
    rw [ren_ren, ren_ren]
    exact congrArg (ren · _) (funext fun n => a (n+1) (by omega))
  | succ _ ih =>
    rw [ren_ren, ren_ren]
    exact ih (fun n h => a (n+1) (by omega))

private theorem index (l : Lookup Γ i T) : i < Γ.length := by
  induction l with
  | zero => simp
  | succ _ ih => simp [ih]

private theorem rigid {a b : Tm S} (c : Conv (app (var i) a) (app (var j) b)) : i = j := by
  obtain ⟨_, p, q⟩ := c.join
  obtain ⟨_, rfl, _⟩ := ContextForce.spine p
  obtain ⟨_, e, _⟩ := ContextForce.spine q
  exact Tm.var.inj (Tm.app.inj e).1

private theorem shifted (W : Tm S) (ρ : Nat → Nat) :
    (up W).ren (under ρ) = up (W.ren ρ) := by
  unfold up
  rw [ren_ren, ren_ren]; rfl

/-- A variable declared outside the binder may only be followed by
    a strictly older external variable or by the new binder itself. -/
theorem older (d : D P Γ m T) (h : Visit i L X m) (z : Visit (j+1) M Y X) :
    i < j+1 := by
  obtain ⟨_, _, l, c⟩ := (info d h).2
  let σ (n : Nat) := if n < i then n+1 else n
  have a : _ := fixed l (ρ := under σ) (τ := id) (by
    rintro (_|n) p
    · omega
    · simp [under, σ, show ¬ n < i by omega])
  rw [renId] at a
  have v := convRen c (under σ)
  rw [a] at v
  have k := (piParts (piParts (v.symm.trans c)).1).2
  change Conv ((up (up X)).ren (under (under σ))) (up (up X)) at k
  rw [shifted, shifted] at k
  have u := convRen (convRen k Nat.pred) Nat.pred
  unfold up at u
  rw [Thin.lower, Thin.lower, Thin.lower, Thin.lower] at u
  have p := ((Conv.red (Red.ren z σ)).symm.trans u).trans (.red z)
  have e : σ j + 1 = j + 1 := rigid (i := σ j + 1) (piParts p).2
  unfold σ at e
  split at e <;> omega

private theorem stop {s : S} {a : Tm S} (c : Conv (app (var i) a) (sort s)) : False := by
  obtain ⟨_, p, q⟩ := c.join
  cases q.fromSort
  obtain ⟨_, e, _⟩ := ContextForce.spine p
  cases e

private theorem blocked {s : S} {a : Tm S}
    (c : Conv (app (lam L (var 1)) a) (sort s)) : False := by
  have f : Conv (var 0) (sort s) := (Conv.red (Red.beta (b := var 1))).symm.trans c
  obtain ⟨_, p, q⟩ := f.join
  have t := p.preserve (Q := fun m => m = var 0) (by rintro _ _ rfl k; cases k; rfl) rfl
  cases t
  cases q.fromSort

/-- If the head is its own binder, the result must be convertible to a
    sort. The next demanded codomain would give a variable or neutral. -/
theorem self (d : D P Γ m T) (h : Visit 0 L X m) (z : Visit j M Y X) : False := by
  cases view (Subject.reduction d h) with
  | prod _ b _ _ =>
    cases view b with
    | app f _ e =>
      cases view f with
      | varAt l c =>
        cases l
        have g := (piParts ((Conv.red (Red.ren z Nat.succ)).symm.trans c)).2
        have v := (convSub g (single (lam L (var 1)))).trans e
        cases j with
        | zero => exact blocked (L := L) v
        | succ j => exact stop (i := j+1) v

/-- The sample is a path of n visits. The sequences beyond it are ignored. -/
def Chain (U L : Nat → Tm S) (head : Nat → Nat) (n : Nat) :=
  ∀ i, i < n → Visit (head i) (L i) (U (i+1)) (U i)

variable {U Dm : Nat → Tm S} {head : Nat → Nat}

private theorem room (d : D P Γ (U 0) T) (h : Chain U Dm head n) (long : 2 ≤ n) :
    0 < head 0 ∧ n + head 0 ≤ Γ.length + 2 := by
  induction n generalizing U Dm head T with
  | zero => omega
  | succ n ih =>
    have a := h 0 (by omega)
    have b := h 1 (by omega)
    obtain ⟨⟨_, x⟩, _, _, l, _⟩ := info d a
    have bound := index l
    simp only [List.length_cons] at bound
    have pos : 0 < head 0 := by
      cases eq : head 0 with
      | zero =>
        rw [eq] at a
        exact (self d a b).elim
      | succ => omega
    refine ⟨pos, ?_⟩
    by_cases next : 2 ≤ n
    · have t : Chain (U ∘ Nat.succ) (Dm ∘ Nat.succ) (head ∘ Nat.succ) n :=
        fun i hi => h (i+1) (by omega)
      obtain ⟨p, q⟩ := ih x t next
      change 0 < head 1 at p
      change n + head 1 ≤ Γ.length + 2 at q
      cases eq : head 1 with
      | zero => omega
      | succ j =>
        rw [eq] at b
        have := older d a b
        omega
    · omega

/-- Any specification, any annotations, any reductions, including beneath
    binders. Head variables can vary from one product to the next. -/
theorem bound (d : D P Γ (U 0) T) (h : Chain U Dm head n) :
    n ≤ Γ.length + 1 := by
  by_cases long : 2 ≤ n
  · obtain ⟨p,q⟩ := room d h long
    omega
  · omega

theorem finite (d : D P Γ (U 0) T) :
    ¬ (∀ i, Visit (head i) (Dm i) (U (i+1)) (U i)) := by
  intro a
  have t : Chain U Dm head (Γ.length + 2) := fun i _ => a i
  have := bound d t
  omega

private theorem grow {e : S} (a : P.ax e e) (r : P.rule e e e)
    (x : R P Γ X (sort e)) : R P (K e e X :: Γ) (W e e X) (sort e) := by
  have s := (valid x).sorts a
  have p := Has.prod s (.wk x s) r
  have k := Has.prod p (.wk s p) r
  have v := Has.wk x k
  have f : R P (up X :: K e e X :: Γ) (var 1) (K e e (up (up X))) := by
    have b := Has.wk (.start k) v
    change R P _ _ (up (up (K e e X))) at b
    simp only [up, K, ren, ren_ren] at b ⊢
    exact b
  have h := Has.wk (.wk s k) v
  have y := Has.abs (.wk (.start v) h) (.prod h (.wk (.wk v v) h) r)
  have g : R P (up X :: K e e X :: Γ) (tag e) (sort e) :=
    .app (B := sort e) f y
  have z := Has.abs (.prod v g r) (.prod k (.wk s k) r)
  exact .app (B := sort e) (.wk z k) (.start k)

/-- Positive control in every table with e:e and (e,e,e). Each new
    product has a head redex. The n heads use all n external variables. -/
theorem long {e : S} (a : P.ax e e) (r : P.rule e e e) (n : Nat) :
    ∃ Γ U, List.length Γ = n ∧ R P Γ (U 0) (sort e) ∧
      Chain U (fun _ => sort e) Nat.succ n := by
  induction n with
  | zero => exact ⟨[], fun _ => sort e, rfl, .ax a, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨Γ, U, l, x, h⟩ := ih
    let V : Nat → Tm S
      | 0 => W e e (U 0)
      | i+1 => up (U i)
    refine ⟨K e e (U 0) :: Γ, V, by simp [l], grow a r x, ?_⟩
    rintro (_|i) t
    · exact (step e e (U 0)).red
    · exact Red.ren (h i (by omega)) Nat.succ

end FrontierResearch.PairWitness.Rank
