import FrontierResearch.TwinStream

namespace FrontierResearch.HeadFrame
open Tm WeakHead TwinStream Regular Uniqueness
universe u
variable {S : Type u} {m n t f b x y A B X Y Z U V : Tm S} {ρ : Nat → Nat}
  {σ : Nat → Tm S} {s : S} {P : Spec S} {Γ : List (Tm S)}

def frame (s : S) (A Z X Y : Tm S) :=
  pi A (pi Z (app (var 0) (lam X (app (app (lam Y (var 0)) (var 0)) (sort s)))))

/-- A single step has no choice of contractum. -/
private theorem det (h : Step m n) (p : Step m t) : n = t := by
  induction h generalizing t with
  | root => cases p with
    | root => rfl
    | left g => cases g
  | left g ih =>
    cases p with
    | root => cases g
    | left j => rw [ih j]

private theorem same (h : Head m n) (p : Head m t) (a : n = pi A B) (b : t = pi U V) :
    n = t := by
  induction h with
  | nil =>
    cases p with
    | nil => rfl
    | cons h _ => cases a; cases h
  | cons h _ i =>
    cases p with
    | nil => cases b; cases h
    | cons j k => cases det h j; exact i k a

private theorem stepSub (h : Step m n) (σ : Nat → Tm S) : Step (m.sub σ) (n.sub σ) := by
  induction h with
  | root => rw [sub_inst]; exact .root
  | left _ i => exact .left i

theorem mapHead (h : Head m n) (σ : Nat → Tm S) : Head (m.sub σ) (n.sub σ) := by
  induction h with
  | nil => exact .nil
  | cons p _ i => exact .cons (stepSub p σ) i

def Ready (m : Tm S) := ∃ A B, Head m (pi A B)

private theorem readyOf (h : ToPi m) : Ready m := by
  induction h with
  | found => exact ⟨_, _, .nil⟩
  | next p _ i =>
    obtain ⟨_, _, k⟩ := i
    exact ⟨_, _, .cons p k⟩

private theorem binder {T : Tm S} (g : D P (X :: Γ) (app (var 0) (sort s)) T) :
    Ready X := by
  cases view g with
  | app d _ _ =>
    cases view d with
    | varAt l p =>
      cases l
      obtain ⟨_, q, r⟩ := p.join
      obtain ⟨_, _, rfl, _, _⟩ := r.pi_inv
      have v := q.sub (single X)
      rw [← inst, inst_ren_succ] at v
      exact readyOf (standard v)

/-- Obtaining the product uses ordinary typing only. No requirement
    that the two annotations agree is needed. -/
theorem demand (h : D P Γ (frame s A Z X Y) t) :
    (∃ z, D P (Z :: A :: Γ) X (sort z)) ∧ Ready X := by
  obtain ⟨_, d⟩ := codomain h
  obtain ⟨_, g⟩ := codomain d
  cases view g with
  | app _ a _ =>
    cases view a with
    | abs f p _ => exact ⟨domain p, binder (Subject.reduction f (.app .beta .refl))⟩

/-- Each parameter stays fixed or receives one extra function.
    No typing, closure, or uniformity is required of that function. -/
def Layer (σ : Nat → Tm S) := ∀ i, σ i = var i ∨ ∃ f, σ i = app f (var i)

theorem Layer.up (h : Layer σ) : Layer (lift σ) := by
  intro i
  cases i with
  | zero => exact .inl rfl
  | succ i =>
    rcases h i with p | ⟨g,p⟩
    · exact .inl (by rw [lift, p]; rfl)
    · exact .inr ⟨g.ren Nat.succ, by rw [lift, p]; rfl⟩

private theorem varInv (h : Layer σ) {i} (p : m.sub σ = var i) : m = var i := by
  cases m with
  | var j =>
    change σ j = var i at p
    rcases h j with r | ⟨_,r⟩ <;> rw [r] at p
    · exact p
    · cases p
  | _ => cases p

private theorem piInv (h : Layer σ) (p : m.sub σ = pi A B) :
    ∃ a b, m = pi a b ∧ a.sub σ = A ∧ b.sub (lift σ) = B := by
  cases m with
  | var j =>
    change σ j = pi A B at p
    rcases h j with r | ⟨_,r⟩ <;> rw [r] at p <;> cases p
  | pi a b => exact ⟨_,_,rfl, Tm.pi.inj p⟩
  | _ => cases p

private theorem lamInv (h : Layer σ) (p : m.sub σ = lam A B) :
    ∃ a b, m = lam a b ∧ a.sub σ = A ∧ b.sub (lift σ) = B := by
  cases m with
  | var j =>
    change σ j = lam A B at p
    rcases h j with r | ⟨_,r⟩ <;> rw [r] at p <;> cases p
  | lam a b => exact ⟨_,_,rfl, Tm.lam.inj p⟩
  | _ => cases p

private theorem appInv (h : Layer σ) (p : m.sub (lift σ) = app f b)
    (d : ∀ i, b ≠ var (i+1)) :
    ∃ x y, m = app x y ∧ x.sub (lift σ) = f ∧ y.sub (lift σ) = b := by
  cases m with
  | var j =>
    cases j with
    | zero => cases p
    | succ i =>
      change (σ i).ren Nat.succ = app f b at p
      rcases h i with r | ⟨_,r⟩ <;> rw [r] at p
      · cases p
      · exact (d i (Tm.app.inj p).2.symm).elim
  | app a b => exact ⟨_,_,rfl, Tm.app.inj p⟩
  | _ => cases p

private theorem sortInv (h : Layer σ) (p : m.sub σ = sort s) : m = sort s := by
  cases m with
  | var j =>
    change σ j = sort s at p
    rcases h j with r | ⟨_,r⟩ <;> rw [r] at p <;> cases p
  | sort t => exact p
  | _ => cases p

theorem reflect (h : Layer σ) (p : m.sub σ = frame s A Z X Y) :
    ∃ a z x y, m = frame s a z x y ∧ x.sub (lift (lift σ)) = X := by
  obtain ⟨a,_,rfl,_,p₁⟩ := piInv h p
  obtain ⟨z,_,rfl,_,p₂⟩ := piInv h.up p₁
  obtain ⟨_,_,rfl,f,p₃⟩ := appInv h.up p₂ (by intros i e; cases e)
  cases varInv h.up.up f
  obtain ⟨x,_,rfl,r,p₄⟩ := lamInv h.up.up p₃
  obtain ⟨_,_,rfl,p₅,q⟩ := appInv h.up.up p₄ (by intros i e; cases e)
  cases sortInv h.up.up.up q
  obtain ⟨_,_,rfl,p₆,b₁⟩ := appInv h.up.up p₅ (by intros i e; cases e)
  cases varInv h.up.up.up b₁
  obtain ⟨y,_,rfl,_,b₂⟩ := lamInv h.up.up.up p₆
  cases varInv h.up.up.up.up b₂
  exact ⟨a,z,x,y,rfl,r⟩


/-- If the original type is ready, the whole head computation to its
    first product survives substitution. Inspect the product before
    substitution to recover the demanded annotation one layer earlier. -/
theorem recover (g : D P Γ m t) (d : Ready m) (l : Layer σ)
    (h : Head (m.sub σ) (frame s A Z X Y)) :
    ∃ a z x y r, Head m (frame s a z x y) ∧ x.sub (lift (lift σ)) = X ∧
      D P (z :: a :: Γ) x (sort r) ∧ Ready x := by
  obtain ⟨b,c,k⟩ := d
  have eq := same (mapHead k σ) h
    (show (pi b c).sub σ = pi _ _ from rfl)
    (show frame s A Z X Y = pi _ _ from rfl)
  obtain ⟨a,z,x,y,e,r⟩ := reflect l eq
  rw [e] at k
  obtain ⟨⟨r₀,v⟩,p⟩ := demand (Subject.reduction g k.red)
  exact ⟨a,z,x,y,r₀,k,r,v,p⟩

def mass : Tm S → Nat
  | app f x | lam f x | pi f x => mass f + mass x + 1
  | _ => 0

theorem renameMass (m : Tm S) (ρ : Nat → Nat) : mass (m.ren ρ) = mass m := by
  induction m generalizing ρ <;> simp only [ren, mass, *]

private theorem growPair (pair : Tm S → Tm S → Tm S)
    (e : ∀ a b, mass (pair a b) = mass a + mass b + 1)
    (p : x = A ∨ mass A < mass x) (q : y = B ∨ mass B < mass y) :
    pair x y = pair A B ∨ mass (pair A B) < mass (pair x y) := by
  rw [e,e]
  rcases p with rfl | g <;> rcases q with rfl | k
  · exact .inl rfl
  · exact .inr (Nat.succ_lt_succ (Nat.add_lt_add_left k _))
  · exact .inr (Nat.succ_lt_succ (Nat.add_lt_add_right g _))
  · exact .inr (Nat.succ_lt_succ (Nat.add_lt_add g k))

theorem Layer.grows (h : Layer σ) (m : Tm S) :
    m.sub σ = m ∨ mass m < mass (m.sub σ) := by
  induction m generalizing σ with
  | var i =>
    rcases h i with p | ⟨_,p⟩
    · exact .inl p
    · right; rw [sub,p]; exact Nat.zero_lt_succ _
  | sort => exact .inl rfl
  | app a b i j => exact growPair app (fun _ _ => rfl) (i h) (j h)
  | pi a b i j => exact growPair pi (fun _ _ => rfl) (i h) (j h.up)
  | lam a b i j => exact growPair lam (fun _ _ => rfl) (i h) (j h.up)

def Commutes (σ : Nat → Tm S) (ρ : Nat → Nat) :=
  ∀ i, lift (lift σ) (ρ i) = (σ i).ren ρ

theorem Commutes.up (c : Commutes σ ρ) : Commutes (lift σ) (under ρ) := by
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    change (lift (lift σ) (ρ i)).ren Nat.succ = ((σ i).ren Nat.succ).ren (under ρ)
    rw [c i,ren_ren,ren_ren]
    rfl

/-- A return to a renamed copy of the starting term cannot use an
    added layer. Otherwise the annotation in the open product would
    give a strictly smaller example in the extended context. -/
theorem rigid (g : D P Γ m t) (d : Ready m) (l : Layer σ) (c : Commutes σ ρ)
    (h : Head (m.sub σ) (frame s A Z (m.ren ρ) Y)) : m.sub σ = m := by
  suffices ∀ k, mass m < k → mass m < mass (m.sub σ) → False by
    exact (l.grows m).resolve_right (this _ (Nat.lt_succ_self _))
  intro k
  induction k generalizing m t Γ ρ σ A Z Y with
  | zero => intro lt; exact (Nat.not_lt_zero _ lt).elim
  | succ k ih =>
    intro lt grows
    obtain ⟨a,z,x,y,r,p,e,u,w⟩ := recover g d l h
    have f : (x.sub (lift (lift σ))).sub (lift (lift σ)) = (m.sub σ).ren ρ := by
      rw [e,sub_ren,ren_sub]
      exact congrArg (fun τ => m.sub τ) (funext c)
    have smaller : mass x < mass (x.sub (lift (lift σ))) := by
      rcases l.up.up.grows x with b | b
      · rw [b,e] at f
        have eq := congrArg mass f
        rw [renameMass,renameMass] at eq
        exact (Nat.ne_of_lt grows eq).elim
      · exact b
    apply ih u w l.up.up c.up.up
      (show Head (x.sub (lift (lift σ))) (frame s _ _ (x.ren (under (under ρ))) _) from
        by rw [e]; exact p.ren ρ)
    · rw [e,renameMass] at smaller
      exact Nat.lt_of_lt_of_le smaller (Nat.le_of_lt_succ lt)
    · exact smaller

/-- It suffices that the endpoint is ordinarily typed, in any context.
    The substitution need not be a well typed map. -/
theorem noOpenStep (l : Layer σ) (changed : m.sub σ ≠ m)
    (h : Head (m.sub σ) (frame s A Z ((m.ren Nat.succ).ren Nat.succ) Y))
    (v : D P Γ (frame s A Z ((m.ren Nat.succ).ren Nat.succ) Y) V) : False := by
  obtain ⟨⟨_,g⟩,d⟩ := demand v
  have c : Commutes σ (fun i => i.succ.succ) := by
    intro i
    change ((σ i).ren Nat.succ).ren Nat.succ = _
    rw [ren_ren]
  have p := h.ren (fun i => i.succ.succ)
  rw [← ren_ren (m.sub σ) Nat.succ Nat.succ, ← sub_ren_succ, ← sub_ren_succ] at p
  have k := rigid g d l.up.up c.up.up p
  rw [sub_ren_succ,sub_ren_succ] at k
  have u := congrArg (fun t => (t.inst m).inst m) k
  simp only [inst_ren_succ] at u
  exact changed u

end FrontierResearch.HeadFrame
