import FrontierResearch.BareResult

namespace FrontierResearch.ResultFamily
open Tm Regular Uniqueness BareResult
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {T U V A B X Y a f : Tm S} {s : S} {n k : Nat} {σ : Nat → Tm S}

/-- A change can occur below several product binders. Record a sorting
    of each common domain so we can transport the change under that binder. -/
inductive Tail (P : Spec S) : Nat → List (Tm S) → Tm S → Tm S → Prop
  | same {n : Nat} {Γ : List (Tm S)} {T : Tm S} : Tail P n Γ T T
  | finish {n : Nat} {Γ : List (Tm S)} {T U : Tm S} :
      Red T U → Bare U → Stable P n Γ U → Tail P n Γ T U
  | cod {n : Nat} {Γ : List (Tm S)} {A B E : Tm S} {s : S} : D P Γ A (sort s) →
      Tail P (n+1) (A :: Γ) B E → Tail P n Γ (pi A B) (pi A E)

theorem Tail.red (h : Tail P n Γ T U) : Red T U := by
  induction h with
  | same => exact .refl
  | finish r => exact r
  | cod _ _ i => exact .pi .refl i

theorem Tail.reform (h : Tail P n Γ T U) (d : R P Γ T (sort s)) : R P Γ U (sort s) := by
  induction h generalizing s with
  | same => exact d
  | finish r b => exact b.restore (valid d) (Subject.reduction (Subject.sound d) r)
  | cod _ _ i =>
    obtain ⟨_, _, x, y, rule⟩ := Pair.form d
    exact .prod x (i y) rule

/-- After substitution an old endpoint need not still be lambda-free.
    Take a further reduct only at that endpoint. -/
theorem Tail.move (h : Tail P n Γ T U) (e : MapTo P .ordinary Γ Δ σ)
    (p : Keeps n k σ) : ∃ V, Red (U.sub σ) V ∧ Tail P k Δ (T.sub σ) V := by
  induction h generalizing k Δ σ with
  | same => exact ⟨_, .refl, .same⟩
  | finish r _ x =>
    have z := x.move e p
    obtain ⟨_, w, b⟩ := z.here e.valid
    exact ⟨_, w, .finish ((r.sub σ).trans w) b (z.change (.red w))⟩
  | cod g _ i =>
    have d := transport g e
    obtain ⟨_, w, b⟩ := i (extend e d) p.lifted
    exact ⟨_, .pi .refl w, .cod d b⟩

private theorem narrowMap (h : D P Γ A (sort s)) (r : Red A X) :
    MapTo P .ordinary (A :: Γ) (X :: Γ) var := by
  have d := Subject.reduction h r
  refine ⟨(valid d).extend d, ?_⟩
  intro i U l
  rw [sub_id]
  cases l with
  | zero => exact .conv rfl (.start d) (.wk h d) (.symm (.red (r.ren _)))
  | succ g => exact .wk ((valid d).vars g) d

/-- Project a change across a reduction of the assigned type. A changed
    domain moves the codomain proof to a different source context. -/
theorem Tail.project (h : Tail P n Γ T U) (r : Red T V) :
    ∃ W, Tail P n Γ V W ∧ Red U W := by
  induction h generalizing V with
  | same => exact ⟨_, .same, r⟩
  | finish q b x => exact ⟨_, .finish (b.down ((Conv.red r).symm.trans (.red q))) b x, .refl⟩
  | @cod n Γ A B E s g _ i =>
    obtain ⟨_, _, rfl, l, t⟩ := r.pi_inv
    obtain ⟨_, a, b⟩ := i t
    have p : Keeps (n+1) (n+1) (var : Nat → Tm S) := fun i g => ⟨i,g,rfl⟩
    obtain ⟨_, u, k⟩ := a.move (narrowMap g l) p
    rw [sub_id] at u k
    exact ⟨_, .cod (Subject.reduction g l) k, .pi l (b.trans u)⟩

theorem Tail.up (h : Tail P n Γ T U) (d : R P Γ A (sort s)) :
    ∃ V, Red (U.ren Nat.succ) V ∧ Tail P (n+1) (A :: Γ) (T.ren Nat.succ) V := by
  let σ := fun i => (var (i+1) : Tm S)
  have a := Subject.sound d
  have e : MapTo P .ordinary Γ (A :: Γ) σ := by
    refine ⟨(valid a).extend a, ?_⟩
    intro i X l
    unfold σ
    rw [← ren_as_sub]
    exact .wk ((valid a).vars l) a
  rw [ren_as_sub, ren_as_sub]
  exact h.move e (fun i b => ⟨i+1,Nat.succ_le_succ b,rfl⟩)

/-- If the whole product changed, its domain is normal. Otherwise the
    old and new domains are equal and may be reduced to match the argument. -/
theorem applyTail (g : R P Γ f U) (h : R P Γ a V)
    (u : Tail P n Γ (pi A B) U) (t : Tail P n Γ A V) :
    ∃ W, Tail P n Γ (B.inst a) W ∧ R P Γ (app f a) W := by
  cases u with
  | same => exact ⟨_, .same, .app (.reduce rfl g (.pi t.red .refl)) h⟩
  | cod d z =>
    have arg := Has.conv rfl (Subject.sound h) d (.symm (.red t.red))
    obtain ⟨_, r, k⟩ := z.move (Barrier.one arg) (Keeps.plug n a)
    exact ⟨_, k, .reduce rfl (.app (.reduce rfl g (.pi t.red .refl)) h) r⟩
  | finish r b z =>
    obtain ⟨_, _, rfl, l, y⟩ := r.pi_inv
    cases b with
    | prod x _ =>
      have arg := Has.reduce rfl h (x.down ((Conv.red t.red).symm.trans (.red l)))
      have c := z.apply (Subject.sound arg)
      obtain ⟨_, q, j⟩ := c.here (valid (Subject.sound h))
      exact ⟨_, .finish ((y.sub (single a)).trans q) j (c.change (.red q)),
        .reduce rfl (.app g arg) q⟩

end FrontierResearch.ResultFamily
