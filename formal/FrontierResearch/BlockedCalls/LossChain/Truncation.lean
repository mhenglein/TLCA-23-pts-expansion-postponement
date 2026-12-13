import FrontierResearch.BlockedCalls.LossChain.Products

namespace FrontierResearch.BlockedCalls.LossChain
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent

/-- Close the omitted tail only after checking the finite open term. -/
theorem finiteFailure (p : Later m (n.inst X)) (w : Book X) (d : D P Γ X L)
    (a : ∀ Y, X ≠ ident Y) (g : D P (L :: Γ) n T) (bad : ¬ Covered m) :
    ¬ Covered n := by
  rintro ⟨A,B,j,q⟩
  have x : Stored (single X) := by
    rintro (_|i) ρ
    · exact w.ren d ρ
    exact .var
  have y : Allowed (single X) (pi A B) := by
    rintro (_|i) Y e
    · exact (a _ e).elim
    cases e
  exact bad (p.covered (instantiate g d)
    ⟨_,_,mapHead j (single X),q.sub (Subject.reduction g j.red) x y⟩)

/-- W i must expose the next application by a nonempty head path.
    Its operators G i may differ and need not take a sort parameter. -/
structure Tower (W G : Nat → Tm S) : Prop where
  next : ∀ i, Strict (W i) (app (G i) (W (i+1)))
  closed : ∀ i, Shut (W i)
  operator : ∀ i, Shut (G i)
  record : ∀ i, Book (W i)

variable {W G : Nat → Tm S} {C : Tm S}

/-- Keep the oldest i operators already traversed out of the term.
    Stop after k more of them at an opaque variable. -/
def cut (G : Nat → Tm S) (i : Nat) : Nat → Tm S
  | 0 => var 0
  | k+1 => app (G i) (cut G (i+1) k)

def plug (x : Tm S) : Nat → Tm S
  | 0 => x
  | i+1 => var (i+1)

def trial (C : Tm S) (G : Nat → Tm S) (k : Nat) := C.sub (plug (cut G 0 k))

private theorem placed (k : Nat) (X : Tm S) :
    (trial C G k).inst X = C.inst ((cut G 0 k).inst X) := by
  unfold trial inst
  rw [sub_sub]
  have e : (fun i => (plug (cut G 0 k) i).sub (single X)) =
      single ((cut G 0 k).sub (single X)) := by
    funext i; cases i <;> rfl
  rw [e]

theorem Tower.approx (h : Tower W G) (k i : Nat) : Approx k (W i) (cut G i k) := by
  induction k generalizing i with
  | zero => exact .stop
  | succ k ih => exact .unfold (h.next i) (.app (.refl _ _) (ih (i+1)))

private theorem isApp (h : Strict m n) : ∃ f a, m = app f a := by
  obtain ⟨_,e,_⟩ := h
  cases e <;> exact ⟨_,_,rfl⟩

theorem Tower.expansion (h : Tower W G) (k i : Nat) :
    Later (W i) ((cut G i k).inst (W (i+k))) := by
  induction k generalizing i with
  | zero => exact .refl _
  | succ k ih =>
    have p := ih (i+1)
    rw [show i+1+k = i+(k+1) from by omega] at p
    rw [cut,inst,sub,h.operator i _]
    obtain ⟨f,a,e⟩ := isApp (h.next i)
    have s := h.next i
    rw [e] at s ⊢
    obtain ⟨_,j,u⟩ := s
    exact .hide (e ▸ h.closed i) (e ▸ h.record i) (.cons j u) (.app (.refl _) p)

/-- Even a single covered finite trial is decisive, if the omitted
    argument has the specified typing. -/
theorem Tower.one (h : Tower W G) (C : Tm S) (k : Nat)
    (w : D P Γ (W k) L) (c : D P (L :: Γ) (trial C G k) T) (f : Covered (trial C G k)) :
    Covered (C.inst (W 0)) := by
  have p : Later (C.inst (W 0)) ((trial C G k).inst (W k)) := by
    rw [placed]
    have z := h.expansion k 0
    rw [Nat.zero_add] at z
    exact (Later.refl _).inst z
  apply Classical.byContradiction
  intro no
  have a : ∀ Y, W k ≠ ident Y := by
    intro Y e
    obtain ⟨_,s,_⟩ := h.next k
    rw [e] at s
    cases s
  exact finiteFailure p (h.record k) w a c no f

/-- If the real program fails, every sufficiently deep finite
    unfolding that is typed at the cut also fails the coverage test. -/
theorem Tower.obstruction (h : Tower W G) (C : Tm S) (r : Ready (C.inst (W 0)))
    (no : ¬ Covered (C.inst (W 0))) :
    ∃ K, ∀ k, K ≤ k → Ready (trial C G k) ∧
      ∀ {Γ L T}, D P Γ (W k) L → D P (L :: Γ) (trial C G k) T → ¬ Covered (trial C G k) := by
  obtain ⟨_,_,j⟩ := r
  obtain ⟨K,t⟩ := budget (show Ready ((C.inst (W 0)).ren Nat.succ) from ⟨_,_,j.ren Nat.succ⟩)
  refine ⟨K,?_⟩
  intro k le
  constructor
  · -- The finite term keeps an additional slot at zero. Weaken the
    -- real computation to accommodate that variable.
    have a : Approx k ((C.inst (W 0)).ren Nat.succ) (trial C G k) := by
      rw [inst,ren_sub]
      apply (Approx.refl k C).sub
      rintro (_|i)
      · rw [single,(h.closed 0).renames]
        exact h.approx k 0
      exact .var
    exact t _ _ .nil (a.lower le)
  intro Γ L T w c
  exact fun q => no (h.one C k w c q)

end FrontierResearch.BlockedCalls.LossChain
