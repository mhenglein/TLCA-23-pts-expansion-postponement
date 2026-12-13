import FrontierResearch.FamilyRoute

namespace FrontierResearch.PairedSort
open Tm Regular Uniqueness SortPaths FamilyRoute
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {m n T U A B E X Y a : Tm S} {p q s t : S} {σ τ : Nat → Tm S}

/-- Walk down corresponding inputs and stop on the first diagonal.
    Both input pairs must be jointly possible. No inhabitation is implied. -/
inductive Path (P : Spec S) : S → S → S → Prop
  | stop (s : S) : Path P s s s
  | left {p q a b c d t : S} : p ≠ q → P.rule a b p → P.rule c d q →
      Joint P a c → Joint P b d → Path P a c t → Path P p q t
  | right {p q a b c d t : S} : p ≠ q → P.rule a b p → P.rule c d q →
      Joint P a c → Joint P b d → Path P b d t → Path P p q t

def Repaired (P : Spec S) (Γ : List (Tm S)) (m : Tm S) (q : S) :=
  ∃ v, Red m v ∧ R P Γ v (sort q)

def Failure (P : Spec S) (s : S) :=
  ∃ Γ m, Valid P .only Γ ∧ D P Γ m (sort s) ∧ ¬ Repaired P Γ m s

theorem Failure.activeBelow (h : Failure P s) : ¬ Inert P s := by
  obtain ⟨_,_,v,d,n⟩ := h
  exact fun i => n ⟨_, .refl, (bare d i).restore v d⟩

/-- Quantify over ordinary maps only. An R-valid target supplies the
    context in which one can try to reconstruct the requested sorting. -/
private def Recover (P : Spec S) (Γ : List (Tm S)) (m : Tm S) (p q : S) :=
  (∀ ⦃s⦄, Path P p q s → ¬ Failure P s) →
  ∀ ⦃Δ σ⦄, MapTo P .ordinary Γ Δ σ → Valid P .only Δ → Repaired P Δ (m.sub σ) q

private theorem Recover.prefix (h : Recover P Γ n p q) (r : Red m n) :
    Recover P Γ m p q := by
  intro g Δ σ e v
  obtain ⟨x,b,d⟩ := h g e v
  exact ⟨x,(r.sub σ).trans b,d⟩

private theorem Recover.sub (h : Recover P Γ m p q) (e : MapTo P .ordinary Γ Δ σ) :
    Recover P Δ (m.sub σ) p q := by
  intro g Ξ τ f v
  rw [sub_sub]
  refine h g ⟨f.valid, ?_⟩ v
  intro i T k
  rw [← sub_sub]
  exact transport (e.vars k) f

private theorem diag (h : D P Γ m (sort p)) : Recover P Γ m p p := by
  intro g Δ σ e v
  exact Classical.byContradiction fun n => g (.stop p) ⟨_,_,v, transport h e, n⟩

private theorem form {i j k l : S} (u : P.rule i j p) (w : P.rule k l q)
    (d : D P Γ A (sort i)) (f : D P (A :: Γ) B (sort j))
    (d' : D P Γ A (sort k)) (f' : D P (A :: Γ) B (sort l))
    (left : Recover P Γ A i k) (right : Recover P (A :: Γ) B j l) :
    Recover P Γ (pi A B) p q := by
  by_cases h : p = q
  · subst q
    exact diag (.prod d f u)
  have l₁ := joint d d' (.red .refl)
  have l₂ := joint f f' (.red .refl)
  intro g Δ σ e v
  obtain ⟨X,r,x⟩ := left (fun _ b => g (.left h u w l₁ l₂ b)) e v
  have y := Subject.sound x
  -- Work over X. Only the ordinary map needs conversion at the new variable.
  have a : MapTo P .ordinary (A :: Γ) (X :: Δ) (lift σ) := by
    refine ⟨e.valid.extend y, ?_⟩
    intro z U b
    cases b with
    | zero =>
      rw [sub_ren_succ]
      exact .conv rfl (.start y) (.wk (transport d' e) y) (.symm (.red (r.ren _)))
    | succ t =>
      rw [sub_ren_succ]
      exact .wk (e.vars t) y
  obtain ⟨Y,b,c⟩ := right (fun _ b => g (.right h u w l₁ l₂ b)) a (v.extend x)
  exact ⟨_, .pi r b, .prod x c w⟩

/-- As in InertModel.Compare, store a body comparison *before*
    instantiation. The recursion never restarts on a contractum. -/
private inductive Shape (P : Spec S) :
    List (Tm S) → Tm S → Tm S → Tm S → Prop where
  | same {Γ : List (Tm S)} {m T U : Tm S} : Conv T U → Shape P Γ m T U
  | last {Γ : List (Tm S)} {m T U : Tm S} {p q : S} :
      Recover P Γ m p q →
      Conv (sort p) T → Conv (sort q) U → Shape P Γ m T U
  | more {Γ : List (Tm S)} {m A b X Y T U : Tm S} {r : S} :
      Red m (lam A b) → D P Γ A (sort r) → Shape P (A :: Γ) b X Y →
      Conv (pi A X) T → Conv (pi A Y) U → Shape P Γ m T U

private theorem Shape.move (h : Shape P Γ n T U) (r : Red m n) (l : Conv T X)
    (k : Conv U Y) : Shape P Γ m X Y := by
  cases h with
  | same c => exact .same (l.symm.trans (c.trans k))
  | last f a b => exact .last (f.prefix r) (a.trans l) (b.trans k)
  | more d u i a b => exact .more (r.trans d) u i (a.trans l) (b.trans k)

private theorem Shape.sub (h : Shape P Γ m T U) (e : MapTo P .ordinary Γ Δ σ) :
    Shape P Δ (m.sub σ) (T.sub σ) (U.sub σ) := by
  induction h generalizing Δ σ with
  | same q => exact .same (convSub q _)
  | last f a b => exact .last (f.sub e) (convSub a _) (convSub b _)
  | more d u _ l k j =>
    have a := transport u e
    exact .more (d.sub σ) a (j (extend e a)) (convSub l _) (convSub k _)

private theorem apart (c : Conv (sort p) (pi A E)) : False := by
  obtain ⟨_, h, j⟩ := c.join
  obtain ⟨_, _, rfl, _⟩ := j.pi_inv
  cases h.fromSort

private theorem Shape.call (h : Shape P Γ m (pi A E) (pi X Y)) (g : D P Γ a A) :
    Shape P Γ (app m a) (E.inst a) (Y.inst a) := by
  cases h with
  | same q => exact .same (convSub (piParts q).2 (single a))
  | last _ l _ => exact (apart l).elim
  | more d u j l r =>
    have z := Barrier.one (.conv rfl g u (piParts l).1.symm)
    exact (j.sub z).move ((Red.app d .refl).trans .beta)
      (convSub (piParts l).2 _) (convSub (piParts r).2 _)

private theorem Shape.stop (h : Shape P Γ m (sort p) (sort q))
    (g : D P Γ m (sort p)) : Recover P Γ m p q := by
  cases h with
  | same e => cases sortEq e; exact diag g
  | last f x y => cases sortEq x; cases sortEq y; exact f
  | more _ _ _ a _ => exact (apart a.symm).elim

private theorem compare (g : D P Γ m T) (h : D P Γ m U) : Shape P Γ m T U := by
  induction m generalizing Γ T U with
  | var =>
    cases view g with
    | varAt a x =>
      cases view h with
      | varAt b y => cases lookupEq a b; exact .same (x.symm.trans y)
  | sort =>
    cases view g with
    | ax _ x =>
      cases view h with
      | ax r y => exact .last (fun _ _ _ _ v => ⟨_, .refl, v.sorts r⟩) x y
  | pi _ _ i j =>
    cases view g with
    | prod a b u x =>
      cases view h with
      | prod k m v y =>
        exact .last (form u v a b k m ((i a k).stop a) ((j b m).stop b)) x y
  | lam _ _ _ i =>
    cases view g with
    | abs b u x =>
      cases view h with
      | abs k _ y =>
        obtain ⟨_, a⟩ := domain u
        exact .more .refl a (i b k) x y
  | app _ _ i _ =>
    cases view g with
    | app b a x =>
      cases view h with
      | app k _ y => exact ((i b k).call a).move .refl x y

/-- Even the initial sorting on the left need only hold in D.
    The failure premise excludes *every reduct*, not just the input. -/
theorem diagonal (v : Valid P .only Γ) (d : D P Γ m (sort p))
    (f : D P Γ n (sort q)) (e : Conv m n) (bad : ¬ Repaired P Γ m q) :
    ∃ s, Path P p q s ∧ Failure P s := by
  apply Classical.byContradiction
  intro none
  obtain ⟨T,r,t⟩ := e.join
  have a := Subject.reduction d r
  have h := ((compare a (Subject.reduction f t)).stop a).prefix r
  have idMap : MapTo P .ordinary Γ Γ var := by
    refine ⟨valid d, ?_⟩
    intro i U k
    rw [sub_id]
    exact (valid d).vars k
  apply bad
  simpa only [sub_id] using h (fun s path fail => none ⟨s,path,fail⟩) idMap v

theorem repair (v : Valid P .only Γ) (d : D P Γ m (sort p))
    (f : D P Γ n (sort q)) (e : Conv m n) (ok : ∀ ⦃s⦄, Path P p q s → Inert P s) :
    Repaired P Γ m q := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,path,failure⟩ := diagonal v d f e bad
  exact failure.activeBelow (ok path)

end FrontierResearch.PairedSort
