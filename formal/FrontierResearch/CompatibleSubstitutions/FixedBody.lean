import FrontierResearch.CompatibleSubstitutions.OneHead

namespace FrontierResearch.CompatibleSubstitutions.OneHead
open Tm Regular ContextStep ContextInput HeadCall
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {X U a T V B L A b h : Tm S} {e : S}

/-- No sorting assumption on the principal result. -/
theorem principal {n E : Tm S} (l : Red (call a) n)
    (g : R P (pi A B :: Γ) n E) : Red (sh (B.inst a)) E := by
  obtain ⟨_, rfl, j⟩ := ContextForce.spine l
  obtain ⟨_, _, f, _, t⟩ := Pair.appInv g
  have k : Red (pi (sh A) (underOne B)) _ := Pair.varInv f .zero
  obtain ⟨_, _, eq, _, c⟩ := k.pi_inv
  cases eq
  unfold sh
  rw [ren_inst]
  exact (Root.arg _ j).trans ((c.sub _).trans t)

/-- All possible changes of argument and codomain collapse to one
    sorted product over the original prefix. -/
theorem recoverArrow (r : Rules P e) (u : R P Γ (pi A B) (sort e))
    (t : R P Γ T (sort e)) (ans : Answer P Γ e X (pi A B) a T) :
    ∃ E s, Red (B.inst a) E ∧ R P Γ (arrow e E) (sort s) := by
  obtain ⟨_, l, _, y⟩ := read r u t ans
  obtain ⟨_, _, rfl, k, j⟩ := Root.fromLam l
  cases k.fromSort
  obtain ⟨_, _, _, d, w⟩ := Repair.generation y
  obtain ⟨_, _, z, v, rule⟩ := Pair.form w
  have m := (valid w).sorts r.ax
  have q := j.sub (single (sort e))
  rw [← Tm.inst, inst_ren_succ] at q
  have p := principal q (instantiate d m)
  have g := Thin.drop (valid u) (instantiate v m) p
  have i := p.ren Nat.pred
  rw [Thin.lower] at i
  have o := Thin.drop (valid u) z (m := sort e) .refl
  exact ⟨_,_, i, .prod o (.wk g o) rule⟩

theorem fixed (r : Rules P e) (u : R P Γ (pi A B) (sort e))
    (t : R P Γ T (sort e)) (g : R P (pi A B :: Γ) (call a) (sh (B.inst a)))
    (p : Red T (B.inst a)) (x : Red X (pi A B)) :
    Answer P Γ e X (pi A B) a T ↔
      R P (sh (pi A B) :: K e T :: Γ) (body e a) (sort e) := by
  constructor
  · intro ans
    obtain ⟨_, _, l, v⟩ := recoverArrow r u t ans
    exact keep r u t (.reduce rfl g (l.ren _)) (p.trans l) v
  · exact fun d => ⟨_,_,_, .pi (x.ren _) .refl, .refl, d⟩

/-- The only expression changing in the answer product is its domain. -/
def Unchanged (P : Spec S) (e : S) :=
  ∀ {Γ X A B a T}, R P Γ X (sort e) → R P Γ (pi A B) (sort e) →
    Erasing.One X (pi A B) → R P Γ T (sort e) →
    Erasing.One (sh T) (sh (B.inst a)) →
    R P (X :: Γ) (call a) (sh T) → R P (pi A B :: Γ) (call a) (sh (B.inst a)) →
    (¬ R P (pi A B :: Γ) (call a) (sh T)) →
    R P (sh (pi A B) :: K e T :: Γ) (body e a) (sort e)

theorem equivalent (r : Rules P e) : Test P e ↔ Unchanged P e := by
  constructor
  · intro h Γ X A B a T x u p t l g y n
    have j := l.red.ren Nat.pred
    rw [Thin.lower, Thin.lower] at j
    exact (fixed r u t y j p.red).mp (h ⟨_,_,rfl,rfl⟩ x u p t l g y n)
  · intro h Γ X U a T V z x u p t l g y n
    obtain ⟨_,_,rfl,rfl⟩ := z
    exact ⟨_,_,_,.pi (p.red.ren _) .refl,.refl,h x u p t l g y n⟩

theorem fixedCriterion : (∀ (S : Type u) (P : Spec S), EP P) ↔ Unchanged Universal.Ω none :=
  universal.trans (equivalent ContextForce.rules)

/-- Replay only the redex body inside the new codomain. The actual
    argument's assigned type L does not need an R sort. -/
theorem plug (d : Plan P older (A :: Γ) b B) (y : R P Γ a L) (p : Red A L) :
    Repair.Infer P Γ (b.inst a) (B.inst a) := by
  apply (replay d (σ := Tm.single a) (Δ := Γ) ?_).1
  refine ⟨valid y, ?_⟩
  intro i D k
  cases k with
  | zero =>
    rw [← Tm.inst, inst_ren_succ]
    exact ⟨⟨_,p,y⟩, fun h => (h rfl).elim⟩
  | succ k =>
    rw [← Tm.inst, inst_ren_succ]
    exact ⟨⟨_,.refl,(valid y).vars k⟩, fun _ => (valid y).vars k⟩

theorem taggedRepair {s : S} (r : Rules P e) (k : R P Γ h (checker e A B))
    (w : R P Γ (pi A B) (sort s)) (d : Plan P older (A :: Γ) b B)
    (y : R P Γ a L) (p : Red A L)
    (x : R P Γ (former A h (lam A b)) (sort e))
    (u : R P Γ (latter A h b) (sort e)) :
    R P (sh (latter A h b) :: K e (app (app h a) (app (lam A b) a)) :: Γ)
      (body e a) (sort e) := by
  obtain ⟨_, t⟩ := useBefore k (.abs (original d) w) x y p
  obtain ⟨_, l, g⟩ := plug d y p
  have f : R P Γ (app h a) (pi (B.inst a) (sort e)) :=
    .app (B := pi B (sort e)) (.reduce rfl k (.pi p .refl)) y
  have v : R P Γ (app (app h a) (b.inst a)) (sort e) :=
    .app (B := sort e) (.reduce rfl f (.pi l .refl)) g
  exact place r t u (useAfter (h := h) (b := b) u y p) v (.app .refl .beta)

end FrontierResearch.CompatibleSubstitutions.OneHead
