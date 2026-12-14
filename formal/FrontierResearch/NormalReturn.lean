import FrontierResearch.Demand

namespace FrontierResearch.NormalReturn
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A B T L b m n f g a c : Tm S} {s : S}
  {k l : Nat → Bool} {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat}

/-- Marks refer to original variables, never to a newly bound variable. -/
def up (k : Nat → Bool) : Nat → Bool
  | 0 => false
  | i+1 => k i

def marked (k : Nat → Bool) : Tm S → Bool
  | var i => k i
  | app f _ => marked k f
  | _ => false

/-- Contract only at spines headed by a marked variable in the source. -/
def call : Bool → Tm S → Tm S → Tm S
  | true, lam _ b, a => b.inst a
  | _, f, a => app f a

def tr (k : Nat → Bool) (σ : Nat → Tm S) : Tm S → Tm S
  | var i => σ i
  | sort s => sort s
  | lam A b => lam (tr k σ A) (tr (up k) (lift σ) b)
  | pi A B => pi (tr k σ A) (tr (up k) (lift σ) B)
  | app f a => call (marked k f) (tr k σ f) (tr k σ a)

theorem fire (p : Bool) (f a : Tm S) : Red (app f a) (call p f a) := by
  cases p <;> cases f <;> first | exact .refl | exact .beta

theorem start (k : Nat → Bool) (σ : Nat → Tm S) (m : Tm S) :
    Red (m.sub σ) (tr k σ m) := by
  induction m generalizing k σ with
  | var | sort => exact .refl
  | lam _ _ i j => exact .lam (i _ _) (j _ _)
  | pi _ _ i j => exact .pi (i _ _) (j _ _)
  | app _ _ i j => exact (Red.app (i k σ) (j k σ)).trans (fire _ _ _)

theorem markedRen (f : Tm S) (h : ∀ i, k i = l (ρ i)) :
    marked k f = marked l (f.ren ρ) := by
  induction f with
  | var => exact h _
  | app _ _ i _ => exact i
  | _ => rfl

theorem rename (m : Tm S) (marks : ∀ i, k i = l (ρ i))
    (vars : ∀ i, (σ i).ren ψ = τ (ρ i)) :
    (tr k σ m).ren ψ = tr l τ (m.ren ρ) := by
  induction m generalizing k l σ τ ρ ψ with
  | var => exact vars _
  | sort => rfl
  | app f a i j =>
    simp only [tr, ren, ← i marks vars, ← j marks vars, ← markedRen f marks]
    cases marked k f <;> cases tr k σ f <;> first | rfl | exact ren_inst _ _ _
  | lam _ _ i j | pi _ _ i j =>
    have h : ∀ n, up k n = up l (under ρ n) := by
      rintro (_ | n)
      · rfl
      · exact marks n
    have z : ∀ n, (lift σ n).ren (under ψ) = lift τ (under ρ n) := by
      rintro (_ | n)
      · rfl
      · simp only [lift, under, ← vars, ren_ren]
    simp only [tr, ren, i marks vars, j h z]

theorem shift (k : Nat → Bool) (σ : Nat → Tm S) (m : Tm S) :
    (tr k σ m).ren Nat.succ = tr (up k) (lift σ) (m.ren Nat.succ) :=
  rename m (fun _ => rfl) (fun _ => rfl)

theorem markedSub (h : marked k f = true)
    (z : ∀ i, k i = true → marked l (δ i) = true) : marked l (f.sub δ) = true := by
  induction f with
  | var => exact z _ h
  | app _ _ i _ => exact i h
  | _ => cases h

theorem markedRed (h : marked k f = true) (r : Red f g) : marked k g = true := by
  induction r with
  | refl => exact h
  | trans _ _ i j => exact j (i h)
  | app _ _ i _ => exact i h
  | _ => cases h

/-- The contractum of an old marked call follows both reductions.
    Other calls may acquire a new contraction. -/
theorem callSub {p q : Bool} (keep : p = true → q = true)
    (x : Red (f.sub ε) g) (y : Red (a.sub ε) c) :
    Red ((call p f a).sub ε) (call q g c) := by
  have plain := (Red.app x y).trans (fire q g c)
  cases p with
  | false => exact plain
  | true =>
    cases f with
    | lam A b =>
      obtain ⟨_, _, rfl, _, w⟩ := Root.fromLam x
      rw [keep rfl, call, call, sub_inst]
      exact (w.sub (single _)).trans (Root.arg _ y)
    | _ => exact plain

theorem substitute (m : Tm S) (keep : ∀ i, k i = true → marked l (δ i) = true)
    (args : ∀ i, Red ((σ i).sub ε) (tr l τ (δ i))) :
    Red ((tr k σ m).sub ε) (tr l τ (m.sub δ)) := by
  induction m generalizing k l σ τ δ ε with
  | var => exact args _
  | sort => exact .refl
  | app f a i j =>
    exact callSub (fun h => markedSub h keep) (i keep args) (j keep args)
  | lam _ _ i j | pi _ _ i j =>
    have p : ∀ n, up k n = true → marked (up l) (lift δ n) = true := by
      rintro (_ | n) h
      · cases h
      · rw [lift, ← markedRen (δ n) (k := l) (l := up l) (ρ := Nat.succ) (fun _ => rfl)]
        exact keep n h
    have u : ∀ n, Red ((lift σ n).sub (lift ε)) (tr (up l) (lift τ) (lift δ n)) := by
      rintro (_ | n)
      · exact .refl
      · rw [lift, sub_ren_succ, lift, ← shift]
        exact (args n).ren _
    first | exact .lam (i keep args) (j p u) | exact .pi (i keep args) (j p u)

theorem plug (k : Nat → Bool) (σ : Nat → Tm S) (B a : Tm S) :
    Red ((tr (up k) (lift σ) B).inst (tr k σ a)) (tr k σ (B.inst a)) := by
  apply substitute
  · rintro (_ | i) h
    · cases h
    · exact h
  · rintro (_ | i)
    · exact .refl
    · change Red (((σ i).ren Nat.succ).inst _) (σ i)
      rw [inst_ren_succ]
      exact .refl

theorem reduce (k : Nat → Bool) (σ : Nat → Tm S) (h : Red m n) :
    Red (tr k σ m) (tr k σ n) := by
  induction h generalizing k σ with
  | refl => exact .refl
  | trans _ _ i j => exact (i k σ).trans (j k σ)
  | beta => exact Red.beta.trans (plug k σ _ _)
  | pi _ _ i j => exact .pi (i _ _) (j _ _)
  | lam _ _ i j => exact .lam (i _ _) (j _ _)
  | @app f g a c r _ i j =>
    have h := callSub (ε := var) (p := marked k f) (q := marked k g)
      (f := tr k σ f) (a := tr k σ a) (fun w => markedRed w r)
      (by rw [sub_id]; exact i k σ) (by rw [sub_id]; exact j k σ)
    rwa [sub_id] at h

end FrontierResearch.NormalReturn
