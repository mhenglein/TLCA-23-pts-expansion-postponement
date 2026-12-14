import FrontierResearch.VisibleArgumentFamily

namespace FrontierResearch.VisibleArgument
open Tm Regular
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p s t : S}
  {T U m A f g B X V W a c : Tm S} {σ : Nat → Tm S} {i j k l : Nat} {d : Tm S}
  {F G : Nat → Tm S → Tm S → Prop}

/-- A result after an application records its generic origin and a
    recoverable argument. The old residual and new result need only
    be convertible, since different copies may reduce differently. -/
inductive Trace (P : Spec S) : (Nat → Tm S → Tm S → Prop) →
    List (Tm S) → Tm S → Tm S → Prop where
  | same {F Γ T : _} : Trace P F Γ T T
  | family {F : Nat → Tm S → Tm S → Prop} {Γ i T A B : _} :
      F i A B → Conv T (pi A B) → Trace P F Γ T (pi A B)
  | seen {F : Nat → Tm S → Tm S → Prop} {Γ i m a A B : _} :
      F i A B → Shows i B → Shows i m → D P Γ a A → Conv (B.inst a) (m.inst a) →
      Trace P F Γ (m.inst a) (B.inst a)
  | cod {F Γ A B X s : _} : D P Γ A (sort s) →
      Trace P (Up F) (A :: Γ) B X → Trace P F Γ (pi A B) (pi A X)

theorem Trace.conv (h : Trace P F Γ T U) : Conv T U := by
  induction h with
  | same => exact .red .refl
  | family _ g => exact g
  | seen _ _ _ _ g => exact g.symm
  | cod _ _ j =>
    obtain ⟨_, l, r⟩ := j.join
    exact (Conv.red (.pi .refl l)).trans (.symm (.red (.pi .refl r)))

theorem Trace.move (h : Trace P F Γ T U) (v : MapTo P .ordinary Γ Δ σ)
    (w : Carries F G σ) : Trace P G Δ (T.sub σ) (U.sub σ) := by
  induction h generalizing G Δ σ with
  | same => exact .same
  | family f c =>
    obtain ⟨_, _, t⟩ := w f
    exact .family t (convSub c σ)
  | seen f o u t c =>
    obtain ⟨_, l, p⟩ := w f
    have g := convSub c σ
    rw [sub_inst, sub_inst] at g ⊢
    exact .seen p (o.map l) (u.map l) (transport t v) g
  | cod y _ j =>
    have g := transport y v
    exact .cod g (j (extend v g) w.lifted)

theorem Trace.up (h : Trace P F Γ T U) (d : R P Γ A (sort s)) :
    Trace P (Up F) (A :: Γ) (sh T) (sh U) := by
  have x := Subject.sound d
  have v : MapTo P .ordinary Γ (A :: Γ) (fun i => var (i+1)) := by
    refine ⟨(valid x).extend x, ?_⟩
    intro i T l
    rw [← ren_as_sub]
    exact .wk ((valid x).vars l) x
  unfold sh
  rw [ren_as_sub, ren_as_sub]
  exact h.move v (carriesUp F)

theorem Trace.sorted (h : Trace P F Γ T U) (w : Good P Γ F)
    (d : R P Γ T (sort s)) : R P Γ U (sort s) := by
  induction h generalizing s with
  | same => exact d
  | family f c =>
    obtain ⟨_, x⟩ := (w f).form.2
    exact (w f).form.1.retype x (Subject.sound d) c.symm
  | seen f o u t c => exact ((w f).visible o).restore u t c d
  | cod _ _ j =>
    obtain ⟨_, _, x, y, r⟩ := Pair.form d
    exact .prod x (j (w.up x) y) r

theorem lowerMap (d : D P Γ A (sort s)) (r : Red A X) :
    MapTo P .ordinary (A :: Γ) (X :: Γ) var := by
  have t := Subject.reduction d r
  refine ⟨(valid t).extend t, ?_⟩
  intro i T g
  rw [sub_id]
  cases g with
  | zero => exact .conv rfl (.start t) (.wk d t) (.symm (.red (r.ren _)))
  | succ l => exact .wk ((valid t).vars l) t

theorem Trace.project (h : Trace P F Γ T U) (r : Red T V) :
    ∃ W, Trace P F Γ V W ∧ Red U W := by
  induction h generalizing V with
  | same => exact ⟨_, .same, r⟩
  | family f c => exact ⟨_, .family f ((Conv.red r).symm.trans c), .refl⟩
  | @seen _ _ _ _ _ _ B f o u t c =>
    obtain ⟨_, _, g, x, rfl⟩ := VisibleArgument.project u r
    have p := Root.arg B g
    exact ⟨_, .seen f o x (Subject.reduction t g)
      ((Conv.red p).symm.trans (c.trans (.red r))), p⟩
  | cod d _ i =>
    obtain ⟨_, _, rfl, l, t⟩ := r.pi_inv
    obtain ⟨_, g, a⟩ := i t
    have z := g.move (lowerMap d l) (carriesId _)
    rw [sub_id, sub_id] at z
    exact ⟨_, .cod (Subject.reduction d l) z, .pi l a⟩

theorem Shows.noPi (h : Shows i m) (a : Tm S) (e : m.inst a = pi A B) : False := by
  obtain ⟨_, k, p⟩ := h
  have f := p.head.sub (σ := single a) (k := i) rfl
  have r := k.sub (single a)
  rw [← inst, e] at r
  obtain ⟨_, _, eq, _⟩ := r.pi_inv
  rw [eq] at f
  cases f

theorem Trace.apply (w : Good P Γ F) (g : R P Γ f U) (y : R P Γ a V)
    (u : Trace P F Γ (pi A B) U) (t : Trace P F Γ A V) :
    ∃ W, Trace P F Γ (B.inst a) W ∧ R P Γ (app f a) W := by
  generalize eq : pi A B = m at u
  cases u with
  | same =>
    cases eq
    exact ⟨_, .same, NormalTelescope.applyConv g y t.conv.symm⟩
  | cod d z =>
    cases eq
    have j := Has.conv rfl (Subject.sound y) d t.conv.symm
    exact ⟨_, z.move (Barrier.one j) (carriesPlug F a), NormalTelescope.applyConv g y t.conv.symm⟩
  | seen _ _ v _ _ => exact (v.noPi _ eq.symm).elim
  | family p c =>
    subst m
    obtain ⟨l, k⟩ := Uniqueness.piParts c
    have u := t.conv.symm.trans l
    cases w p with
    | last a₀ =>
      obtain ⟨_, w₀⟩ := a₀.typed
      obtain ⟨_, d⟩ := domain w₀
      have j := Has.conv rfl (Subject.sound y) (Subject.sound d) u
      exact ⟨_, .seen p a₀.visible (a₀.visible.conv k.symm) j (convSub k.symm (single _)),
        NormalTelescope.applyConv g y u⟩
    | more _ _ v =>
      have h := convSub k (single a)
      have m := NormalTelescope.applyConv g y u
      rw [← inst, ← inst, inst_ren_succ] at h
      rw [inst_ren_succ] at m
      exact ⟨_, .family v h, m⟩

end FrontierResearch.VisibleArgument
