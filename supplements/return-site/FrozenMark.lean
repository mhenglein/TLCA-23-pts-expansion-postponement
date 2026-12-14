import FrozenSwitch

namespace FrontierResearch.Frozen
open Tm Regular
open NormalTelescope (applyConv)
open Uniqueness (piParts)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {G Γ Δ Z : List (Tm S)} {s t : S} {A B X Y T U V W F : Tm S}
  {u v a b c f g h n r x y z m : Tm S} {σ τ : Nat → Tm S} {i j l : Nat}
open Uniqueness (view)
open ResidualCall (Source Site call reflMap)
variable {H : Source S} {d M N : Tm S} {ρ : Nat → Nat} {p q o : S}

/- Adapt C112's marked steps. H.ctx now lists only the binders
   above G. Every origin map keeps the entire ambient context. -/
theorem Shift.comp (k : Shift P G Γ Δ σ) (j : Shift P G Δ Z τ) :
    Shift P G Γ Z (fun i => (σ i).sub τ) := by
  refine ⟨DependentRead.maps k.ordinary j.ordinary, ?_⟩
  intro i
  rw [k.fixed, sub, j.fixed]

theorem Shift.lower (d : D P (Γ ++ G) A (sort s)) (l : Red A X) :
    Shift P G (A :: Γ) (X :: Γ) var :=
  ⟨VisibleArgument.lowerMap d l, fun _ => rfl⟩

def From (P : Spec S) (G : List (Tm S)) (H : Source S) (Γ : List (Tm S)) (A b a : Tm S) :=
  ∃ σ, Shift P G H.ctx Γ σ ∧ Red (H.ann.sub σ) A ∧
    Red (H.body.sub (lift σ)) b ∧ Red (H.arg.sub σ) a

theorem From.start (v : Valid P .ordinary (Γ ++ G)) :
    From P G ⟨Γ,A,b,a⟩ Γ A b a := by
  have h : lift (var : Nat → Tm S) = var := by funext i; cases i <;> rfl
  refine ⟨_, ⟨reflMap v, fun _ => rfl⟩, ?_⟩
  simp only [h, sub_id]
  exact ⟨.refl, .refl, .refl⟩

theorem From.move (h : From P G H Γ A b a) (j : Shift P G Γ Δ δ) :
    From P G H Δ (A.sub δ) (b.sub (lift δ)) (a.sub δ) := by
  obtain ⟨σ, k, x, y, z⟩ := h
  have g : (fun i => (lift σ i).sub (lift δ)) = lift (fun i => (σ i).sub δ) := by
    funext i
    cases i with
    | zero => rfl
    | succ n => exact sub_ren_succ (σ n) δ
  refine ⟨_, k.comp j, ?_, ?_, ?_⟩
  · rw [← sub_sub]; exact x.sub _
  · rw [← g, ← sub_sub]; exact y.sub _
  · rw [← sub_sub]; exact z.sub _

theorem From.change (h : From P G H Γ A b a) (j : Shift P G Γ Δ var) :
    From P G H Δ A b a := by
  have k : lift (var : Nat → Tm S) = var := by funext i; cases i <;> rfl
  simpa only [k, sub_id] using h.move j

theorem From.red (h : From P G H Γ A b a) (r : Red A X) (t : Red b d) (u : Red a c) :
    From P G H Γ X d c := by
  obtain ⟨_, k, x, y, z⟩ := h
  exact ⟨_, k, x.trans r, y.trans t, z.trans u⟩

inductive Mark (P : Spec S) (G : List (Tm S)) (H : Source S) : List (Tm S) → Tm S → Tm S → Prop
  | var {Γ i : _} : Mark P G H Γ (var i) (var i)
  | sort {Γ s : _} : Mark P G H Γ (sort s) (sort s)
  | app {Γ f g a c : _} : Mark P G H Γ f g → Mark P G H Γ a c → Mark P G H Γ (app f a) (app g c)
  | lam {Γ A X b d : _} : Mark P G H Γ A X → Mark P G H (A :: Γ) b d →
      Mark P G H Γ (lam A b) (lam X d)
  | pi {Γ A X B Y : _} : Mark P G H Γ A X → Mark P G H (A :: Γ) B Y →
      Mark P G H Γ (pi A B) (pi X Y)
  | beta {Γ A b d a c : _} : From P G H Γ A b a → Mark P G H (A :: Γ) b d →
      Mark P G H Γ a c → Mark P G H Γ (app (lam A b) a) (d.inst c)

theorem Mark.id (m : Tm S) : Mark P G H Γ m m := by
  induction m generalizing Γ with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j

theorem Mark.par (r : Mark P G H Γ m n) : Par m n := by
  induction r with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j
  | beta _ _ _ i j => exact .beta i j

theorem Mark.red (r : Mark P G H Γ m n) : Red m n := r.par.red

theorem Mark.move (r : Mark P G H Γ m n) (x : D P (Γ ++ G) m T)
    (y : Shift P G Γ Δ σ) : Mark P G H Δ (m.sub σ) (n.sub σ) := by
  induction r generalizing Δ σ T with
  | var => exact .id _
  | sort => exact .sort
  | app _ _ i j =>
    cases view x with
    | app f a _ => exact .app (i f y) (j a y)
  | lam _ _ i j =>
    cases view x with
    | abs b p _ =>
      obtain ⟨_, a⟩ := domain p
      exact .lam (i a y) (j b (y.up (transport a y.ordinary)))
  | pi _ _ i j =>
    cases view x with
    | prod a b _ _ => exact .pi (i a y) (j b (y.up (transport a y.ordinary)))
  | beta g _ _ i j =>
    obtain ⟨_, _, a, b, u⟩ := call x
    rw [sub_inst]
    exact .beta (g.move y) (i b (y.up (transport a y.ordinary))) (j u y)

theorem Mark.change (r : Mark P G H Γ m n) (x : D P (Γ ++ G) m T)
    (y : Shift P G Γ Δ Tm.var) : Mark P G H Δ m n := by
  simpa only [sub_id] using r.move x y

theorem Mark.wk (r : Mark P G H Γ m n) (x : D P (Γ ++ G) m T) (a : D P (Γ ++ G) A (Tm.sort s)) :
    Mark P G H (A :: Γ) (sh m) (sh n) := by
  simp only [sh, ren_as_sub]
  apply r.move x
  refine ⟨⟨(valid a).extend a, ?_⟩, fun _ => rfl⟩
  intro i X l
  rw [← ren_as_sub]
  exact .wk ((valid a).vars l) a

theorem mark (r : Site H m n) (x : D P (Γ ++ G) m T) : Mark P G (H.over Γ) Γ m n := by
  induction r generalizing Γ T with
  | root => exact .beta (.start (valid x)) (.id _) (.id _)
  | fn _ i => cases view x with | app f _ _ => exact .app (i f) (.id _)
  | arg _ i => cases view x with | app _ a _ => exact .app (.id _) (i a)
  | ann _ i =>
    cases view x with
    | abs _ p _ => obtain ⟨_, d⟩ := domain p; exact .lam (i d) (.id _)
  | body _ i =>
    rw [Source.overOver]
    cases view x with | abs u _ _ => exact .lam (.id _) (i u)
  | dom _ i => cases view x with | prod a _ _ _ => exact .pi (i a) (.id _)
  | cod _ i =>
    rw [Source.overOver]
    cases view x with | prod _ u _ _ => exact .pi (.id _) (i u)

end FrontierResearch.Frozen
