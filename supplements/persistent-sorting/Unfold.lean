import FrontierResearch.LambdaInputCriterion

/-! Finite open unfoldings in arbitrary pure type systems.

At depth i, replace a supplied term σ i by an open expression θ i
with the *next* supply. One whole development of the old supply must
still reach this instance. A visible lambda must remain visible in
the open expression. Later exposure of lambdas is permitted.
-/

namespace FrontierResearch.Unfold
open Tm Regular
open Delay (advance)
open LambdaInput (Cofinal)
open Root (Handles)
open ExtraArgument.Fixed (NonLam NF)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {q : S}
  {m v w f a t T B : Tm S} {σ θ τ : Nat → Tm S} {k n : Nat}

private theorem tick (t : Tm S) : Red t (dev t) := (Par.id t).triangle.red

private theorem point (m : Tm S) (r : ∀ i, Red (σ i) (τ i)) :
    Red (m.sub σ) (m.sub τ) := by
  have up {σ τ : Nat → Tm S} (w : ∀ i, Red (σ i) (τ i)) :
      ∀ i, Red (lift σ i) (lift τ i) := by
    rintro (_|i)
    · exact .refl
    · exact (w i).ren _
  induction m generalizing σ τ with
  | var => exact r _
  | sort => exact .refl
  | pi _ _ i j => exact .pi (i r) (j (up r))
  | lam _ _ i j => exact .lam (i r) (j (up r))
  | app _ _ i j => exact .app (i r) (j r)

/-- Only the direction from a visible lambda to its open counterpart
    matters. Neither side needs to stay a non-lambda under reduction. -/
structure Layer (σ θ τ : Nat → Tm S) : Prop where
  path : ∀ i, Red (dev (σ i)) ((θ i).sub τ)
  visible : ∀ i {A b}, σ i = lam A b → ∃ X y, θ i = lam X y

theorem Layer.up (l : Layer σ θ τ) : Layer (lift σ) (lift θ) (lift τ) where
  path := by
    rintro (_|i)
    · exact .refl
    · rw [lift,lift,Development.renames,sub_ren_succ]
      exact (l.path i).ren _
  visible := by
    rintro (_|i) A b e
    · cases e
    · rw [lift] at e
      cases h : σ i with
      | lam =>
        obtain ⟨_,_,r⟩ := l.visible _ h
        rw [lift,r]
        exact ⟨_,_,rfl⟩
      | _ => rw [h] at e; cases e

private theorem Layer.full (l : Layer σ θ τ) (i : Nat) :
    Red (dev (σ i)) ((dev (θ i)).sub τ) :=
  (l.path i).trans ((tick _).sub τ)

private theorem place (g : Red (dev f) ((dev t).sub τ))
    (h : ∀ {A b}, f = lam A b → ∃ X y, t = lam X y)
    (r : Red (dev a) ((dev v).sub τ)) :
    Red (dev (app f a)) ((dev (app t v)).sub τ) := by
  cases f with
  | lam L b =>
    obtain ⟨_,_,rfl⟩ := h rfl
    obtain ⟨_,_,eq,_,l⟩ := Root.fromLam g
    cases eq
    rw [dev,dev,sub_inst]
    exact (l.sub _).trans (Root.arg _ r)
  | _ =>
    apply Red.trans (.app g r)
    cases t with
    | lam => rw [dev,dev,sub_inst]; exact .beta
    | _ => exact .refl

theorem Layer.develop (l : Layer σ θ τ) (m : Tm S) :
    Red (dev (m.sub σ)) ((dev (m.sub θ)).sub τ) := by
  induction m generalizing σ θ τ with
  | var => exact l.full _
  | sort => exact .refl
  | pi _ _ i j => exact .pi (i l) (j l.up)
  | lam _ _ i j => exact .lam (i l) (j l.up)
  | app f a i j =>
    apply place (i l) _ (j l)
    intro A b h
    cases f with
    | var => exact l.visible _ h
    | lam => exact ⟨_,_,rfl⟩
    | _ => cases h

theorem Layer.opening (l : Layer σ θ τ) (m : Tm S) :
    Red (m.sub σ) ((m.sub θ).sub τ) := by
  rw [sub_sub]
  exact point _ (fun i => (tick _).trans (l.path i))

private theorem last (k : Nat) (m : Tm S) :
    advance (k+1) m = dev (advance k m) := by
  induction k generalizing m with
  | zero => rfl
  | succ _ ih => exact ih (dev m)

private theorem past (k : Nat) (m : Tm S) (θ : Nat → Tm S) :
    Red ((advance k m).sub θ) (advance k (m.sub θ)) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [last,last]
    exact (point _ (fun i => tick (θ i))).trans
      ((Development.substitutes _ _).trans (Development.mono ih))

abbrev Supply (S : Type u) := Nat → Nat → Tm S
variable {x c : Supply S}

/-- The code and the supply at each index may differ. -/
def System (x c : Supply S) := ∀ i, Layer (x i) (c i) (x (i+1))

/-- No substitution of the remaining inputs at the boundary. -/
def finite (c : Supply S) (m : Tm S) : Nat → Tm S
  | 0 => m
  | i+1 => (finite c m i).sub (c i)

theorem System.diagonal (g : System x c) (m : Tm S) (k : Nat) :
    Red (advance k (m.sub (x 0))) ((advance k (finite c m k)).sub (x k)) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [last,last,finite]
    exact (Development.mono ih).trans (((g k).develop _).trans
      ((Development.mono (past k _ _)).sub _))

/-- A path of k parallel rounds can be continued into every open
    unfolding of depth at least k, after restoring its remaining inputs. -/
theorem System.factor (g : System x c) (p : Parallel.Rounds k (m.sub (x 0)) v)
    (l : k ≤ n) : Red v ((advance k (finite c m n)).sub (x n)) := by
  induction l with
  | refl => exact (Delay.bound p).trans (g.diagonal m k)
  | @step i _ ih =>
    rw [finite]
    exact ih.trans (((g i).opening _).trans ((past k _ _).sub _))

/-- Only the final supply has to be typed for this implication.
    It preserves the assignment as written, with that supply applied. -/
theorem System.restore (g : System x c) (p : Parallel.Rounds k (m.sub (x 0)) v)
    (l : k ≤ n) (d : MapTo P .only Γ Δ (x n))
    (r : Red (advance k (finite c m n)) w) (u : R P Γ w T) :
    Red v (w.sub (x n)) ∧ R P Δ (w.sub (x n)) (T.sub (x n)) :=
  ⟨(g.factor p l).trans (r.sub _),transport u d⟩

/-- Even a single sort at each horizon suffices. The depth and open
    context may be selected *after* the horizon has been specified. -/
theorem System.cofinal (g : System x c) (h : ∀ k, ∃ n Γ w q, k ≤ n ∧
    MapTo P .only Γ Δ (x n) ∧ Red (advance k (finite c m n)) w ∧ R P Γ w (sort q)) :
    Cofinal P Δ (m.sub (x 0)) := by
  intro y r
  obtain ⟨k,p⟩ := Parallel.count r
  obtain ⟨_,_,_,_,l,d,s,u⟩ := h k
  obtain ⟨a,b⟩ := g.restore p l d s u
  exact ⟨_,_,a,b⟩

private theorem progress (k : Nat) (m : Tm S) : Red m (advance k m) := by
  induction k generalizing m with
  | zero => exact .refl
  | succ _ i => exact (tick m).trans (i _)

theorem System.often (g : System x c) (h : ∀ k, ∃ n Γ, k ≤ n ∧
    MapTo P .only Γ Δ (x n) ∧ Cofinal P Γ (finite c m n)) :
    Cofinal P Δ (m.sub (x 0)) := by
  apply g.cofinal
  intro k
  obtain ⟨n,Γ,l,d,z⟩ := h k
  obtain ⟨w,q,r,u⟩ := z (progress k _)
  exact ⟨n,Γ,w,q,l,d,r,u⟩

/-- With compatible assignments the result also works away from
    literal sorts. Meeting assignments only uses reduction in R. -/
theorem System.handles (g : System x c) (h : ∀ k, ∃ n Γ U, k ≤ n ∧
    MapTo P .only Γ Δ (x n) ∧ Handles P Γ (finite c m n) U ∧ Conv (U.sub (x n)) T) :
    Handles P Δ (m.sub (x 0)) T := by
  intro y r
  obtain ⟨k,p⟩ := Parallel.count r
  obtain ⟨n,Γ,U,l,d,z,f⟩ := h k
  obtain ⟨w,A,s,t,u⟩ := z (progress k _)
  obtain ⟨a,b⟩ := g.restore p l d s u
  obtain ⟨_,j,e⟩ := (f.symm.trans (.red (t.sub _))).join
  exact ⟨_,_,a,j,.reduce rfl b e⟩

/-- No R sorting anywhere below the indicated term. -/
def Lost (P : Spec S) (Γ : List (Tm S)) (m : Tm S) : Prop :=
  ∀ ⦃w⦄, Red m w → ∀ q, ¬ R P Γ w (sort q)

/-- One fixed round k suffices simultaneously for every later depth.
    An arbitrary open context is allowed whenever its supply is typed. -/
theorem System.loss (g : System x c) (h : ¬ Cofinal P Δ (m.sub (x 0))) :
    ∃ k, ∀ n, k ≤ n → ∀ Γ, MapTo P .only Γ Δ (x n) →
      Lost P Γ (advance k (finite c m n)) := by
  obtain ⟨v,r,bad⟩ := LambdaInput.loss h
  obtain ⟨k,p⟩ := Parallel.count r
  refine ⟨k,?_⟩
  intro n l Γ d w s q u
  obtain ⟨y,z⟩ := g.restore p l d s u
  exact bad y q z

/-- A single specified sort may be tracked instead of all sorts. -/
theorem System.lossAt (g : System x c) (p : Parallel.Rounds k (m.sub (x 0)) v)
    (h : ∀ ⦃w⦄, Red v w → ¬ R P Δ w (sort q))
    (l : k ≤ n) (d : MapTo P .only Γ Δ (x n)) :
    ∀ ⦃w⦄, Red (advance k (finite c m n)) w → ¬ R P Γ w (sort q) := by
  intro w s u
  obtain ⟨y,z⟩ := g.restore p l d s u
  exact h y z

/-- A typed open term and typed substitutions give a genuine typed
    precursor at each depth. No claim is made about typing each step. -/
theorem typed {G : Nat → List (Tm S)}
    (s : R P (G 0) m (sort q)) (u : ∀ i, MapTo P .only (G i) (G (i+1)) (c i))
    (n : Nat) : R P (G n) (finite c m n) (sort q) := by
  induction n with
  | zero => exact s
  | succ n ih => exact transport ih (u n)

theorem System.failures {G : Nat → List (Tm S)}
    (g : System x c) (s : R P (G 0) m (sort q))
    (u : ∀ i, MapTo P .only (G i) (G (i+1)) (c i))
    (d : ∀ i, MapTo P .only (G i) Δ (x i)) (h : ¬ Cofinal P Δ (m.sub (x 0))) :
    ∃ k, 0 < k ∧ ∀ n, k ≤ n →
      R P (G n) (finite c m n) (sort q) ∧
      D P (G n) (advance k (finite c m n)) (sort q) ∧
      Lost P (G n) (advance k (finite c m n)) := by
  obtain ⟨k,t⟩ := g.loss h
  have pos : 0 < k := by
    cases k with
    | zero => exact False.elim (t 0 (Nat.le_refl _) _ (d 0) .refl q s)
    | succ => exact Nat.zero_lt_succ _
  refine ⟨k,pos,?_⟩
  intro n l
  have p := typed s u n
  exact ⟨p,Subject.reduction (Subject.sound p) (progress k _),t n l _ (d n)⟩

/- One fixed recursive parameter in front of any telescope. -/
def keep (b : Tm S) : Nat → Tm S
  | 0 => b
  | i+1 => var (i+1)

def more (b : Tm S) : Supply S := fun _ => keep b
def actual (r : Nat → Tm S) : Supply S := fun i => single (r i)

variable {b : Tm S} {r : Nat → Tm S}

theorem iterate (p : ∀ i, Red (dev (r i)) (b.inst (r (i+1))))
    (h : ∀ i, NonLam (r i)) : System (actual r) (more b) := by
  intro i
  constructor
  · rintro (_|j)
    · exact p i
    · exact .refl
  · rintro (_|j) _ _ e
    · exact (h i e).elim
    · cases e

theorem plugMap (y : R P Δ a T) : MapTo P .only (T :: Δ) Δ (single a) := by
  refine ⟨valid y,?_⟩
  intro i A l
  cases l with
  | zero =>
    rw [← inst,inst_ren_succ]
    exact y
  | succ e =>
    rw [← inst,inst_ren_succ]
    exact (valid y).vars e

theorem keepMap (y : R P (T :: Δ) b (T.ren Nat.succ)) :
    MapTo P .only (T :: Δ) (T :: Δ) (keep b) := by
  have k (A : Tm S) : (A.ren Nat.succ).sub (keep b) = A.ren Nat.succ := by
    rw [sub_ren,ren_as_sub]
    rfl
  refine ⟨valid y,?_⟩
  intro i A l
  cases l with
  | zero => rw [k]; exact y
  | succ e => rw [k]; exact (valid y).vars (.succ e)

theorem oneHole (p : ∀ i, Red (dev (r i)) (b.inst (r (i+1))))
    (h : ∀ i, NonLam (r i)) (u : ∀ i, R P Δ (r i) T)
    (ok : ∀ k, ∃ n, k ≤ n ∧ Cofinal P (T :: Δ) (finite (more b) m n)) :
    Cofinal P Δ (m.inst (r 0)) := by
  apply System.often (m := m) (iterate p h)
  intro k
  obtain ⟨n,l,g⟩ := ok k
  exact ⟨_,_,l,plugMap (u n),g⟩

theorem oneHoleLoss (p : ∀ i, Red (dev (r i)) (b.inst (r (i+1))))
    (h : ∀ i, NonLam (r i)) (u : ∀ i, R P Δ (r i) T)
    (a₀ : R P (T :: Δ) m (sort q)) (f₀ : R P (T :: Δ) b (T.ren Nat.succ))
    (no : ¬ Cofinal P Δ (m.inst (r 0))) :
    ∃ k, 0 < k ∧ ∀ n, k ≤ n →
      R P (T :: Δ) (finite (more b) m n) (sort q) ∧
      D P (T :: Δ) (advance k (finite (more b) m n)) (sort q) ∧
      Lost P (T :: Δ) (advance k (finite (more b) m n)) :=
  (iterate p h).failures (G := fun _ => T :: Δ) a₀ (fun _ => keepMap f₀)
    (fun i => plugMap (u i)) no

section Boundary
local notation "s₀" => Delay.star

def idS : Tm Unit := lam s₀ (var 0)
def test : Tm Unit := app (var 0) s₀

/-- A visible lambda hidden behind a variable breaks one-round
    simulation even when all substitutions and subjects are typed. -/
theorem hidden :
    R Delay.P [pi s₀ s₀] test s₀ ∧ MapTo Delay.P .only [pi s₀ s₀] [] (single idS) ∧
    (∀ i, Red (dev (single idS i)) ((var i).sub (single idS))) ∧
    ¬ Red (dev (test.inst idS)) ((dev (test.sub var)).inst idS) := by
  have w : R Delay.P [] s₀ s₀ := .ax trivial
  have p : R Delay.P [] (pi s₀ s₀) s₀ := .prod w (.wk w w) trivial
  refine ⟨.app (B := s₀) (.start p) (.wk w p),plugMap (.abs (.start w) p),?_,?_⟩
  · rintro (_|i) <;> exact .refl
  · intro z
    have h := Red.fromSort (s := ()) z
    cases h

/-- A bare unfolding path need not simulate even one round.
    Keeping an unchanged application at every stage is too weak. -/
theorem stationary :
    let a := app idS s₀
    R Delay.P [] a s₀ ∧ NonLam a ∧ Red a ((var 0).inst a) ∧
    ¬ Red (dev a) ((dev (var 0)).inst a) := by
  have w : R Delay.P [] s₀ s₀ := .ax trivial
  have p : R Delay.P [] (pi s₀ s₀) s₀ := .prod w (.wk w w) trivial
  refine ⟨.app (B := s₀) (.abs (.start w) p) w,?_,.refl,?_⟩
  · intro _ _ e; cases e
  · intro z
    have h := Red.fromSort (s := ()) z
    cases h

end Boundary
end FrontierResearch.Unfold
