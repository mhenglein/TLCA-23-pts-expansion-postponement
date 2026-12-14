import FrontierResearch.VisibleArgumentBare

namespace FrontierResearch.VisibleArgument
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open DependentDomain (Firm Determined)
open DependentTransport (Matchable)
open BareResult (Bare)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p s t : S}
  {T U m n Y A f g B X V a b : Tm S} {σ : Nat → Tm S} {ρ : Nat → Nat} {i j k l : Nat}
  {d : Tm S} {F G : Nat → Tm S → Tm S → Prop}

/-- The domain determines all ordinary assignments of the argument
    up to conversion, also under weakenings. -/
def Knows (P : Spec S) (A : Tm S) :=
  ∀ (ρ ψ : Nat → Nat), (∀ i, ψ (ρ i) = i) →
    ∀ {Γ b T}, D P Γ b (A.ren ρ) → R P Γ b T → Conv T (A.ren ρ)

theorem knows (v : Determined P A) : Knows P A := by
  intro ρ ψ a Γ b T u x
  have p : Determined P (A.ren ρ) := by
    rcases v with f|⟨l,t⟩
    · exact .inl f
    refine .inr ⟨?_, ?_⟩
    · intro _ _ k
      have j := k.ren ψ
      rw [DependentDomain.cancelRen a] at j
      exact l j
    · intro _ k
      have j := k.ren ψ
      rw [DependentDomain.cancelRen a] at j
      exact t j
  exact (p.unique u (Subject.sound x)).symm

theorem Knows.here (v : Knows P A) (d : D P Γ b A) (x : R P Γ b T) : Matchable P Γ b A := by
  have t := v id id (fun _ => rfl) (Γ := Γ) (b := b) (T := T)
  rw [Spines.renId] at t
  exact ⟨_, x, t d x⟩

theorem Knows.up (v : Knows P A) : Knows P (sh A) := by
  intro ρ ψ a
  unfold sh
  rw [ren_ren]
  exact v _ (fun i => Nat.pred (ψ i)) (fun i => by rw [a]; rfl)

structure Family (P : Spec S) (Γ : List (Tm S)) (i : Nat) (A B : Tm S) : Prop where
  ready : Knows P A
  shape : NF A ∨ Bare B
  firm : Firm P (pi A B)
  typed : ∃ s, R P Γ (pi A B) (sort s)
  visible : Shows i B

theorem Family.up (v : Family P Γ i A B) (d : R P Γ X (sort s)) :
    Family P (X :: Γ) (i+1) (sh A) (ContextStep.underOne B) := by
  obtain ⟨_, x⟩ := v.typed
  refine ⟨v.ready.up, v.shape.imp (fun n => n.ren _) (fun n => n.rename _),
    v.firm.ren (ρ := Nat.succ) (ψ := Nat.pred) (fun _ => rfl), ⟨_, .wk x d⟩, ?_⟩
  obtain ⟨_, r, h⟩ := v.visible
  have j := h.sub (σ := fun i => var (Tm.under Nat.succ i)) (k := i+2)
    (l := 0) rfl rfl
  rw [← ren_as_sub] at j
  exact ⟨_, r.ren _, j⟩

theorem AtHead.red (h : AtHead i m) (r : Red m n) : AtHead i n :=
  r.preserve (Q := AtHead i) (fun v g => v.par g) h

theorem Shows.rigid (h : Shows i B) (b : Tm S) : Firm P (B.inst b) := by
  obtain ⟨_, j, w⟩ := h
  have m := w.head.sub (σ := single b) (k := i) rfl
  refine .inert ?_ ?_
  · intro _ _ p
    obtain ⟨_, x, y⟩ := ((Conv.red (j.sub (single b))).symm.trans (.red p)).join
    obtain ⟨_, _, rfl, _⟩ := y.pi_inv
    cases m.red x
  · intro _ p
    obtain ⟨_, x, y⟩ := ((Conv.red (j.sub (single b))).symm.trans (.red p)).join
    cases y.fromSort
    cases m.red x

theorem Family.restore (v : Family P Γ i A B) (h : Shows i m)
    (d : D P Γ b A) (u : Conv (B.inst b) (m.inst b)) (x : R P Γ (m.inst b) (sort t)) :
    R P Γ (B.inst b) (sort t) := by
  obtain ⟨_, a⟩ := h.read x
  have y := v.ready.here d a
  obtain ⟨_, g⟩ := v.typed
  obtain ⟨p, l⟩ := codomain g
  apply (v.visible.rigid b).retype (s := p) _ (Subject.sound x) u
  rcases v.shape with n|k
  · exact instantiate l (y.normal n)
  · exact atBare l k (valid x) y

def Up (F : Nat → Tm S → Tm S → Prop) (i : Nat) (A B : Tm S) :=
  ∃ j X Y, F j X Y ∧ i = j+1 ∧ A = sh X ∧ B = ContextStep.underOne Y

inductive Entry (P : Spec S) (Γ : List (Tm S)) (F : Nat → Tm S → Tm S → Prop) :
    Nat → Tm S → Tm S → Prop where
  | last {i A B : _} : Family P Γ i A B → Entry P Γ F i A B
  | more {i A X Y s : _} : Firm P (pi A (sh (pi X Y))) →
      R P Γ (pi A (sh (pi X Y))) (sort s) → F i X Y → Entry P Γ F i A (sh (pi X Y))

theorem Entry.up (g : Entry P Γ F i A B) (x : R P Γ X (sort s)) :
    Entry P (X :: Γ) (Up F) (i+1) (sh A) (ContextStep.underOne B) := by
  cases g with
  | last a => exact .last (a.up x)
  | @more U V p a t v =>
    have y := a.ren (ρ := Nat.succ) (ψ := Nat.pred) (fun _ => rfl)
    have z := Has.wk t x
    have eq : ContextStep.underOne (sh (pi U V)) = sh (sh (pi U V)) := by
      unfold ContextStep.underOne sh
      rw [ren_ren, ren_ren]
      rfl
    change Firm P (pi (sh A) (ContextStep.underOne (sh (pi U V)))) at y
    change R P _ (pi (sh A) (ContextStep.underOne (sh (pi U V)))) _ at z
    rw [eq] at y z ⊢
    exact .more y z ⟨_, _, _, v, rfl, rfl, rfl⟩

theorem Entry.form (w : Entry P Γ F i A B) :
    Firm P (pi A B) ∧ ∃ s, R P Γ (pi A B) (sort s) := by
  cases w with
  | last v => exact ⟨v.firm, v.typed⟩
  | more f t _ => exact ⟨f, _, t⟩

theorem Entry.visible (w : Entry P Γ F i A B) (v : Shows i B) : Family P Γ i A B := by
  cases w with
  | last g => exact g
  | more =>
    obtain ⟨_, k, p⟩ := v
    obtain ⟨_, _, rfl, _⟩ := k.pi_inv
    cases p

def Good (P : Spec S) (Γ : List (Tm S)) (F : Nat → Tm S → Tm S → Prop) :=
  ∀ {i A B}, F i A B → Entry P Γ F i A B

theorem Good.up (g : Good P Γ F) (x : R P Γ X (sort s)) : Good P (X :: Γ) (Up F) := by
  rintro _ _ _ ⟨_, _, _, a, rfl, rfl, rfl⟩
  exact (g a).up x

def Carries (F G : Nat → Tm S → Tm S → Prop) (σ : Nat → Tm S) :=
  ∀ {i A B}, F i A B → ∃ j, σ i = var j ∧ G j (A.sub σ) (B.sub (lift σ))

theorem Carries.lifted (h : Carries F G σ) : Carries (Up F) (Up G) (lift σ) := by
  rintro _ _ _ ⟨_, _, B, a, rfl, rfl, rfl⟩
  obtain ⟨_, t, v⟩ := h a
  refine ⟨_, by rw [lift, t]; rfl, _, _, _, v, rfl, sub_ren_succ _ _, ?_⟩
  unfold ContextStep.underOne
  rw [sub_ren, ren_sub]
  apply congrArg (fun f => B.sub f)
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [Tm.under, lift, ren_ren]

theorem carriesId (F : Nat → Tm S → Tm S → Prop) : Carries F F var := by
  intro i A B h
  have eq : lift (var : Nat → Tm S) = var := by funext n; cases n <;> rfl
  exact ⟨i, rfl, by rw [eq, sub_id, sub_id]; exact h⟩

theorem carriesUp (F : Nat → Tm S → Tm S → Prop) :
    Carries F (Up F) (fun i => var (i+1)) := by
  intro i A B h
  have eq : lift (fun i => var (S := S) (i+1)) = (fun i => var (under Nat.succ i)) := by
    funext n; cases n <;> rfl
  refine ⟨_, rfl, _, _, _, h, rfl, ?_, ?_⟩
  · exact (ren_as_sub A Nat.succ).symm
  · rw [eq, ← ren_as_sub]

theorem carriesPlug (F : Nat → Tm S → Tm S → Prop) (a : Tm S) :
    Carries (Up F) F (single a) := by
  rintro _ _ _ ⟨i, X, Y, h, rfl, rfl, rfl⟩
  refine ⟨i, rfl, ?_⟩
  have eq : (ContextStep.underOne Y).sub (lift (single a)) = Y := by
    unfold ContextStep.underOne
    rw [sub_ren]
    have e : (fun n => lift (single a) (under Nat.succ n)) = var := by
      funext n; cases n <;> rfl
    rw [e, sub_id]
  rwa [← inst, inst_ren_succ, eq]

end FrontierResearch.VisibleArgument
