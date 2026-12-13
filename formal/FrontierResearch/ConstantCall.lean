import FrontierResearch.UniversalTest

namespace FrontierResearch.ConstantCall
open Tm Regular Guard Erasing
universe u v
variable {S : Type u} {Z : Type v} {P : Spec S} {Γ : List (Tm S)} {q s : S}
  {B C b : Tm S}

def wrap (s : S) (B : Tm S) := pi (sort s) (B.ren Nat.succ)
def outer (s : S) (B : Tm S) := lam (wrap s B) (sort s)
def first (s : S) (B : Tm S) := lam B (lam (sort s) (var 1))
def source (s : S) (B b : Tm S) := app (outer s B) (app (first s B) b)
def target (s : S) (B b : Tm S) := app (outer s B) (lam (sort s) (b.ren Nat.succ))

/-- The selected contraction is always at the right child of the root.
    Its body just returns the first argument under one new binder. -/
theorem step (s : S) (B b : Tm S) : One (source s B b) (target s B b) :=
  .arg (.beta (b := lam (sort s) (var 1)))

theorem eraseBoth (s : S) (B b : Tm S) :
    One (source s B b) (sort s) ∧ One (target s B b) (sort s) :=
  ⟨.beta (b := sort s), .beta (b := sort s)⟩

theorem mapSource (f : S → Z) (s : S) (B b : Tm S) :
    changeSort f (source s B b) = source (f s) (changeSort f B) (changeSort f b) := by
  simp only [source, outer, wrap, first, changeSort, renames]

theorem mapTarget (f : S → Z) (s : S) (B b : Tm S) :
    changeSort f (target s B b) = target (f s) (changeSort f B) (changeSort f b) := by
  simp only [target, outer, wrap, changeSort, renames]

def Test (P : Spec S) :=
  ∀ {Γ s B b p}, R P Γ (source s B b) (sort p) →
    ∃ r, R P Γ (target s B b) (sort r)

theorem necessary (h : EP P) : Test P :=
  fun d => Universal.necessary h d (step _ _ _).red

/-- Only the root contraction K b. No sortedness premise on T. -/
def RootTest (P : Spec S) :=
  ∀ {Γ s B b T}, R P Γ (app (first s B) b) T →
    ∃ U, Red T U ∧ R P Γ (lam (sort s) (b.ren Nat.succ)) U

theorem rootNecessary (h : EP P) : RootTest P := by
  intro Γ s B b T k
  have r : Red (app (first s B) b) (lam (sort s) (b.ren Nat.succ)) :=
    .beta (b := lam (sort s) (var 1))
  exact Repair.drop (h _ _ _ (Subject.reduction (Subject.sound k) r))

/-- The old application result reduces to a sort. Instantiating
    with the contracted argument still leads to that sort. -/
theorem ofRoot (h : RootTest P) : Test P := by
  intro Γ s B b p d
  obtain ⟨L,Y,f,k,v⟩ := Pair.appInv d
  obtain ⟨M,r,z⟩ := h k
  have a := Has.app (Has.reduce rfl f (.pi r .refl)) z
  have beta : Par (app (first s B) b) (lam (sort s) (b.ren Nat.succ)) :=
    .beta (.id (lam (sort s) (var 1))) (.id b)
  have j := ((Par.id Y).inst beta).red
  obtain ⟨_,l,t⟩ := (Conv.trans (.symm (.red j)) (.red v)).join
  rw [t.fromSort] at l
  exact ⟨p, .reduce rfl a l⟩

section Guarded
variable {Δ : List (Tm (Option S))} {X Y a T : Tm (Option S)}
abbrev mark : Tm (Option S) := sort none

theorem prepare (v : R (spec P q) Δ X (sort (some q))) :
    R (spec P q) Δ (wrap none X) mark ∧
    R (spec P q) Δ (outer none X) (pi (wrap none X) mark) ∧
    R (spec P q) Δ (first none X) (pi X ((wrap none X).ren Nat.succ)) := by
  have z : R (spec P q) Δ mark mark := (valid v).sorts trivial
  have w : R (spec P q) Δ (wrap none X) mark := .prod z (.wk v z) rfl
  have h : R (spec P q) Δ (pi (wrap none X) mark) mark := .prod w (.wk z w) trivial
  have p : R (spec P q) Δ (pi X ((wrap none X).ren Nat.succ)) mark :=
    .prod v (.wk w v) rfl
  refine ⟨w, .abs (.wk z w) h, .abs ?_ p⟩
  have r : R (spec P q) (X :: Δ) mark mark := .wk z v
  have j : R (spec P q) (X :: Δ) (wrap none (X.ren Nat.succ)) mark :=
    .prod r (.wk (.wk v v) r) rfl
  have e : (wrap none X).ren Nat.succ = wrap none (X.ren Nat.succ) := by
    simp only [wrap, ren, ren_ren]; rfl
  rw [e]
  exact .abs (.wk (.start v) r) j

/-- Only the first domain of K's type moves. The codomain stays put. -/
theorem input (v : R (spec P q) Δ X (sort (some q))) (k : R (spec P q) Δ a Y)
    (c : Conv X Y) : R (spec P q) Δ (source none X a) mark := by
  obtain ⟨_, h, f⟩ := prepare v
  obtain ⟨_,p,r⟩ := c.join
  have d := Has.app (Has.reduce rfl f (.pi p .refl)) (Has.reduce rfl k r)
  rw [inst_ren_succ] at d
  exact Has.app h d

private theorem gate {t r T₀ : Option S} (a : R (spec P q) Δ mark (sort t))
    (rule : (spec P q).rule t r T₀) : r = none ∨ r = some q := by
  cases Uniqueness.view (Subject.sound a) with
  | ax entry eq =>
    cases Uniqueness.sortEq eq
    cases t with
    | some => cases entry
    | none =>
      cases r with
      | none => exact .inl rfl
      | some r =>
        cases T₀ with
        | some => cases rule
        | none => exact .inr (congrArg some rule)

theorem output (h : R (spec P q) Δ (target none X a) T) :
    ∃ E r, R (spec P q) Δ a E ∧ Conv X E ∧
      R (spec P q) Δ E (sort r) ∧ (r = none ∨ r = some q) := by
  obtain ⟨L,_,f,y,_⟩ := Pair.appInv h
  obtain ⟨_,_,r,_,_⟩ := Repair.generation f
  obtain ⟨_,_,eq,l,_⟩ := r.pi_inv
  cases eq
  obtain ⟨E,_,p,k,w⟩ := Repair.generation y
  have c : Conv (wrap none X) (pi mark E) := .trans (.red l) (.symm (.red p))
  have d := convSub (Uniqueness.piParts c).2 (single mark)
  change Conv ((X.ren Nat.succ).inst mark) (E.inst mark) at d
  rw [inst_ren_succ] at d
  obtain ⟨_,_,u,v,rule⟩ := Pair.form w
  have z : R (spec P q) Δ mark mark := (valid h).sorts trivial
  have g := instantiate k z
  rw [inst_ren_succ] at g
  exact ⟨_,_,g,d,instantiate v z,gate u rule⟩

end Guarded

theorem restore {T : Tm (Option S)}
    (r : R (spec P q) (Γ.map up) (target none (up B) (up b)) T) :
    ∃ E, R P Γ b E ∧ Conv B E ∧ R P Γ E (sort q) := by
  obtain ⟨E,t,u,w,g,tag⟩ := output r
  have clean : Old (Γ.map up) := by
    intro x h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact cleanUp _
  obtain ⟨z,y⟩ := reflect u clean (cleanUp b)
  obtain ⟨ok,l⟩ := reflect g clean z
  rcases tag with bad | rfl
  · exact (ok bad).elim
  have e : back q ∘ up = id := funext (backUp q)
  rw [List.map_map, e, List.map_id, backUp] at y
  rw [List.map_map, e, List.map_id] at l
  have eq : Conv (back q (up B)) (back q E) :=
    converts (fun x : Option S => x.getD q) w
  rw [backUp] at eq
  exact ⟨_,y,eq,l⟩

/-- Recover a sorted assignment in the original system at the
    requested sort, even when C itself has no known R sorting. -/
theorem recoverSorted (test : Test (spec P q)) (v : R P Γ B (sort q))
    (k : R P Γ b C) (c : Conv B C) :
    ∃ E, R P Γ b E ∧ Conv B E ∧ R P Γ E (sort q) := by
  have bs : R (spec P q) (Γ.map up) (up B) (sort (some q)) := embed q v
  obtain ⟨_,r⟩ := test (input bs (embed q k) (converts some c))
  exact restore r

theorem sufficient (h : ∀ q, Test (spec P q)) : EP P := by
  apply Repair.criterion.mpr
  intro Γ A b B C s _ _ k r w
  obtain ⟨_,q,a,v,rule⟩ := Pair.form w
  obtain ⟨E,y,c,z⟩ := recoverSorted (h q) v k (.red r)
  exact ⟨E,s,c,y,.prod a z rule⟩

theorem criterion :
    (∀ (S : Type u) (P : Spec S), EP P) ↔ ∀ (S : Type u) (P : Spec S), Test P :=
  ⟨fun all _ _ => necessary (all _ _), fun all _ _ => sufficient (fun _ => all _ _)⟩

theorem rootCriterion :
    (∀ (S : Type u) (P : Spec S), EP P) ↔ ∀ (S : Type u) (P : Spec S), RootTest P :=
  ⟨fun all _ _ => rootNecessary (all _ _),
   fun all _ _ => sufficient (fun _ => ofRoot (all _ _))⟩

/-- Test just final judgments under one fresh, unused binder.
    There is no conversion of the subject or reduction under this binder. -/
def Lift (P : Spec S) :=
  ∀ {Γ s B b q}, P.ax s s → P.rule s q s → R P Γ B (sort q) → Final P Γ b B →
    Final P Γ (lam (sort s) (b.ren Nat.succ)) (wrap s B)

theorem liftNecessary (h : EP P) : Lift P := by
  intro Γ s B b q ax rule d k
  obtain ⟨_,p,y⟩ := Repair.drop k
  have v := Subject.sound d
  have f : D P Γ b B := .conv rfl (Subject.sound y) v (.symm (.red p))
  have z : D P Γ (sort s) (sort s) := (valid v).sorts ax
  exact h _ _ _ (.abs (.wk f z) (.prod z (.wk v z) rule))

theorem liftSufficient (h : ∀ q, Lift (spec P q)) : EP P := by
  apply Repair.criterion.mpr
  intro Γ A b B C s _ _ k r w
  obtain ⟨_,q,a,v,rule⟩ := Pair.form w
  have bs : R (spec P q) ((A :: Γ).map up) (up B) (sort (some q)) := embed q v
  have x : Final (spec P q) ((A :: Γ).map up) (up b) (up B) :=
    .inr ⟨_,_,embed q k,bs,reduces some r⟩
  have lift : Lift (spec P q) := h q
  obtain ⟨_,l,y⟩ := Repair.drop (lift (s := none) (q := some q) trivial rfl bs x)
  obtain ⟨_,f,_⟩ := prepare bs
  have g := Has.app (Has.reduce rfl f (.pi l .refl)) y
  obtain ⟨E,d,c,z⟩ := restore (Γ := A :: Γ) (B := B) (b := b) g
  exact ⟨E,s,c,d,.prod a z rule⟩

theorem liftCriterion :
    (∀ (S : Type u) (P : Spec S), EP P) ↔ ∀ (S : Type u) (P : Spec S), Lift P :=
  ⟨fun all _ _ => liftNecessary (all _ _), fun all _ _ => liftSufficient (fun _ => all _ _)⟩

end FrontierResearch.ConstantCall
