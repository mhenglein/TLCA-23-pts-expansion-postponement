import FrontierResearch.RigidPrefixSupply

namespace FrontierResearch.RigidPrefix
open Tm Regular
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {p s t : S} {A B X Y T V : Tm S}
  {u v a b c d f g h m n r w x y : Tm S} {σ τ : Nat → Tm S} {i j k l : Nat}

/-- Accept a domain when every reduction after supplying locals
    compares successfully. At level zero even the map is unique at each l. -/
def Accept (P : Spec S) (k : Nat) (A : Tm S) :=
  ∀ {l σ V}, Fixes k l σ → Red (A.sub σ) V → Fits P l (A.sub σ) V

theorem Accept.move (h : Accept P k A) (g : Fixes k l σ) : Accept P l (A.sub σ) := by
  intro j τ V x r
  rw [sub_sub] at r ⊢
  exact h (g.comp x) r

theorem Accept.red (h : Accept P k A) (r : Red A X) : Accept P k X :=
  fun {_ _ _} g d => (h g ((r.sub _).trans d)).cut (r.sub _)

theorem Accept.fits (h : Accept P k A) (r : Red A V) : Fits P k A V := by
  have u : Red (A.sub var) V := by rwa [sub_id]
  simpa only [sub_id] using h .id u

theorem beta (v : Accept P k A) (x : R P Γ (app (lam A b) a) T) :
    Answer P k Γ (b.inst a) T := by
  obtain ⟨_, _, f, y, d⟩ := Pair.appInv x
  obtain ⟨_, _, r, g, _⟩ := Repair.generation f
  obtain ⟨_, _, eq, t, l⟩ := r.pi_inv
  cases eq
  exact (replace g (k := k) ⟨_, v.fits t, y⟩).cut ((l.sub (single a)).trans d)

/-- A surviving root may be contracted if every R-typed instance
    answers its assignment. The three components can reduce independently. -/
def Ready (P : Spec S) (k : Nat) (A b a : Tm S) :=
  ∀ {l σ X d c Γ T}, Fixes k l σ → Red (A.sub σ) X → Red (b.sub (lift σ)) d →
    Red (a.sub σ) c → R P Γ (app (lam X d) c) T → Answer P l Γ (d.inst c) T

theorem Ready.move (h : Ready P k A b a) (g : Fixes k l σ) :
    Ready P l (A.sub σ) (b.sub (lift σ)) (a.sub σ) := by
  intro j τ X d c Γ T w t u v
  have f : (fun i => (lift σ i).sub (lift τ)) = lift (fun i => (σ i).sub τ) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact sub_ren_succ (σ i) τ
  rw [sub_sub, f] at u
  rw [sub_sub] at t v
  exact h (g.comp w) t u v

theorem Ready.red (h : Ready P k A b a) (r : Red A X) (t : Red b d) (u : Red a c) :
    Ready P k X d c :=
  fun {_ _ _ _ _ _ _} g i j p => h g ((r.sub _).trans i) ((t.sub _).trans j) ((u.sub _).trans p)

theorem Ready.here (h : Ready P k A b a) (x : R P Γ (app (lam A b) a) T) :
    Answer P k Γ (b.inst a) T := by
  have f : lift (var : Nat → Tm S) = var := by funext i; cases i <;> rfl
  apply h .id _ _ _ x
  all_goals simp only [f, sub_id]; exact .refl

theorem Accept.ready (h : Accept P k A) : Ready P k A b a :=
  fun {_ _ _ _ _ _ _} g t _ _ x => beta (Accept.red (h.move g) t) x

inductive Mark (P : Spec S) : Nat → Tm S → Tm S → Prop
  | var {k i : _} : Mark P k (var i) (var i)
  | sort {k s : _} : Mark P k (sort s) (sort s)
  | app {k f g a c : _} : Mark P k f g → Mark P k a c → Mark P k (app f a) (app g c)
  | lam {k A X b d : _} : Mark P k A X → Mark P (k+1) b d → Mark P k (lam A b) (lam X d)
  | pi {k A X B Y : _} : Mark P k A X → Mark P (k+1) B Y → Mark P k (pi A B) (pi X Y)
  | beta {k A b d a c : _} : Ready P k A b a → Mark P (k+1) b d →
      Mark P k a c → Mark P k (app (lam A b) a) (d.inst c)

theorem Mark.id (m : Tm S) : Mark P k m m := by
  induction m generalizing k with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j

theorem Mark.par (r : Mark P k m n) : Par m n := by
  induction r with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j
  | beta _ _ _ i j => exact .beta i j

theorem Mark.red (r : Mark P k m n) : Red m n := r.par.red

theorem Mark.move (r : Mark P k m n) (g : Fixes k l σ) : Mark P l (m.sub σ) (n.sub σ) := by
  induction r generalizing l σ with
  | var => exact .id _
  | sort => exact .sort
  | app _ _ i j => exact .app (i g) (j g)
  | pi _ _ i j => exact .pi (i g) (j g.up)
  | lam _ _ i j => exact .lam (i g) (j g.up)
  | beta h _ _ i j =>
    rw [sub_inst]
    exact .beta (h.move g) (i g.up) (j g)

theorem Mark.wk (r : Mark P k m n) : Mark P (k+1) (sh m) (sh n) := by
  simp only [sh, ren_as_sub]
  exact r.move .wk

theorem Mark.sub (r : Mark P k m n) (g : Fixes k l σ) (d : ∀ i, Mark P l (σ i) (τ i)) :
    Mark P l (m.sub σ) (n.sub τ) := by
  have up : ∀ {l} {σ τ : Nat → Tm S}, (∀ i, Mark P l (σ i) (τ i)) →
      ∀ i, Mark P (l+1) (lift σ i) (lift τ i) := by
    intro l σ τ h i
    cases i with
    | zero => exact .var
    | succ i => exact (h i).wk
  induction r generalizing l σ τ with
  | var => exact d _
  | sort => exact .sort
  | app _ _ i j => exact .app (i g d) (j g d)
  | pi _ _ i j => exact .pi (i g d) (j g.up (up d))
  | lam _ _ i j => exact .lam (i g d) (j g.up (up d))
  | beta h _ _ i j =>
    rw [sub_inst]
    exact .beta (h.move g) (i g.up (up d)) (j g d)

theorem Mark.inst (r : Mark P (k+1) b d) (t : Mark P k a c) :
    Mark P k (b.inst a) (d.inst c) := by
  apply r.sub (.plug a) (τ := single c)
  intro i
  cases i with
  | zero => exact t
  | succ => exact .var

end FrontierResearch.RigidPrefix
