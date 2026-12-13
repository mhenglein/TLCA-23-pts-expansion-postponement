import FrontierResearch.CompatibleSubstitutions.Exposure
import FrontierResearch.ContextForce

namespace FrontierResearch.CompatibleSubstitutions.OneHead
open Tm Regular ContextStep ContextInput HeadCall
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {X U a T V B L A b h : Tm S} {e : S}

def call (a : Tm S) := app (var 0) (sh a)
def arrow (e : S) (T : Tm S) := pi (sort e) (sh T)
def K (e : S) (T : Tm S) := pi (arrow e T) (sort e)
def body (e : S) (a : Tm S) := app (var 1) (underOne (subject e a))
def W (e : S) (X a : Tm S) := pi (sh X) (body e a)

/-- The right context is Γ,k:K,x:U. Only the independent declarations
    k and x are weakened in the Lean presentation. -/
def Answer (P : Spec S) (Γ : List (Tm S)) (e : S) (X U a T : Tm S) :=
  ∃ D Y s, Red (W e X a) (pi D Y) ∧ Red (sh U) D ∧
    R P (sh U :: K e T :: Γ) Y (sort s)

theorem arrowSort (r : Rules P e) (t : R P Γ T (sort e)) :
    R P Γ (arrow e T) (sort e) := by
  have z := (valid t).sorts r.ax
  exact .prod z (.wk t z) (r.rule _)

theorem binder (r : Rules P e) (t : R P Γ T (sort e)) :
    R P Γ (K e T) (sort e) :=
  .prod (arrowSort r t) (.wk ((valid t).sorts r.ax) (arrowSort r t)) (r.rule _)

theorem keep {s : S} (r : Rules P e) (u : R P Γ U (sort e))
    (t : R P Γ T (sort e)) (g : R P (U :: Γ) (call a) (sh V))
    (p : Red T V) (v : R P Γ (arrow e V) (sort s)) :
    R P (sh U :: K e T :: Γ) (body e a) (sort e) := by
  have z := (valid g).sorts r.ax
  have d : R P (U :: Γ) (subject e a) (sh (arrow e V)) := by
    have w : R P (U :: Γ) (arrow e (sh V)) (sort s) := by
      have y := Has.wk v u
      simpa only [arrow, sh, ren, ren_ren, under] using y
    have j : R P (U :: Γ) (subject e a) (arrow e (sh V)) := .abs (.wk g z) w
    simpa only [arrow, sh, ren, ren_ren, under] using j
  have k := binder r t
  have f := Has.wk (Has.start k) (Has.wk u k)
  have y := below d k
  have l : Red (arrow e T) (arrow e V) := .pi .refl (p.ren _)
  have m := Has.reduce rfl f ((Red.pi l (Red.refl (t := sort e))).ren Nat.succ |>.ren Nat.succ)
  rw [show (sh (arrow e V)).ren (under Nat.succ) = sh (sh (arrow e V)) by
    unfold sh; rw [ren_ren, ren_ren]; rfl] at y
  exact .app (B := sort e) m y

theorem place (r : Rules P e) (t : R P Γ T (sort e)) (x : R P Γ X (sort e))
    (g : R P (X :: Γ) (call a) (sh V)) (v : R P Γ V (sort e)) (p : Red T V) :
    R P (sh X :: K e T :: Γ) (body e a) (sort e) :=
  keep r x t g p (arrowSort r v)

theorem inputs (r : Rules P e) (x : R P Γ X (sort e)) (u : R P Γ U (sort e))
    (p : Red X U) (t : R P Γ T (sort e)) (g : R P (X :: Γ) (call a) (sh T)) :
    R P (K e T :: Γ) (W e X a) (sort e) ∧ R P (K e T :: Γ) (sh U) (sort e) ∧
    R P (sh (W e X a) :: sh U :: K e T :: Γ) (app (var 0) (var 1))
      (((underOne (underOne (body e a)))).inst (var 1)) := by
  have k := binder r t
  have w : R P (K e T :: Γ) (W e X a) (sort e) :=
    .prod (.wk x k) (place r t x g t .refl) (r.rule _)
  have y := Has.wk u k
  exact ⟨w,y,.app (.reduce rfl (.start (.wk w y))
    (((Red.pi (p.ren Nat.succ) (Red.refl (t := body e a))).ren Nat.succ).ren Nat.succ))
    (.wk (.start y) (.wk w y))⟩


theorem repair (r : Rules P e) (u : R P Γ U (sort e)) (p : Red X U)
    (t : R P Γ T (sort e)) (g : R P (U :: Γ) (call a) (sh V))
    (l : Red T V) (v : R P Γ V (sort e)) : Answer P Γ e X U a T :=
  ⟨_,_,_, .pi (p.ren _) .refl, .refl, place r t u g v l⟩

theorem read (r : Rules P e) (u : R P Γ U (sort e)) (t : R P Γ T (sort e))
    (ans : Answer P Γ e X U a T) : Recover P (U :: Γ) (subject e a) := by
  obtain ⟨_, _, _, g, _, d⟩ := ans
  obtain ⟨_, _, eq, _, l⟩ := g.pi_inv
  cases eq
  obtain ⟨_, rfl, j⟩ := ContextForce.spine l
  obtain ⟨_, _, _, y, _⟩ := Pair.appInv d
  have c : R P Γ (lam (arrow e T) (sort e)) (K e T) :=
    .abs (.wk ((valid t).sorts r.ax) (arrowSort r t)) (binder r t)
  let σ := single (lam (arrow e T) (sort e))
  have v : MapTo P .only (K e T :: Γ) Γ σ := by
    refine ⟨valid u, ?_⟩
    intro i D k
    cases k with
    | zero => rw [show (sh (K e T)).sub σ = K e T from inst_ren_succ _ _]; exact c
    | succ k => rw [← Tm.inst, inst_ren_succ]; exact (valid u).vars k
  have z := extend v (A := sh U) (by rw [← Tm.inst, inst_ren_succ]; exact u)
  have q := transport y z
  rw [← Tm.inst, inst_ren_succ] at q
  have b := j.sub (lift σ)
  unfold underOne at b
  rw [sub_ren, show (fun i => lift σ (under Nat.succ i)) = var from by
    funext i; cases i <;> rfl, sub_id] at b
  exact ⟨_, b, _, q⟩

/-- Only ask when the old codomain is impossible. The argument may
    contain arbitrary syntax but comes entirely from Γ. -/
def Test (P : Spec S) (e : S) :=
  ∀ {Γ X U a T V}, (∃ A B, U = pi A B ∧ V = B.inst a) →
    R P Γ X (sort e) → R P Γ U (sort e) → Erasing.One X U →
    R P Γ T (sort e) → Erasing.One (sh T) (sh V) →
    R P (X :: Γ) (call a) (sh T) → R P (U :: Γ) (call a) (sh V) →
    (¬ R P (U :: Γ) (call a) (sh T)) → Answer P Γ e X U a T

theorem necessary (r : Rules P e) (ep : EP P) : Test P e := by
  intro Γ X U a T V _ x u p t _ g _ _
  obtain ⟨w, y, f⟩ := inputs r x u p.red t g
  obtain ⟨_, s, b, d⟩ := Pair.necessary ep w y f
  obtain ⟨_, _, l, j, k⟩ := (exactPair w y (s := s)).mp ⟨_, b, d⟩
  exact ⟨_,_,_,l,j,k⟩

theorem calls (r : Rules P e) (test : Test P e) : HeadCall.Test P := by
  intro Γ A b a T d
  obtain ⟨_, _, f, y, _⟩ := Pair.appInv d
  obtain ⟨B, _, p, x, w⟩ := Repair.generation f
  obtain ⟨_, _, eq, l, _⟩ := p.pi_inv
  cases eq
  obtain ⟨i, j, _⟩ := ContextForce.encode r x w y l
  have k := prepare r w
  have h : R P (checker e A B :: Γ) (var 0) (checker e (sh A) (underOne B)) := .start k
  have g : R P (checker e A B :: Γ) (lam (sh A) (underOne b)) (pi (sh A) (underOne B)) :=
    .wk (.abs x w) k
  obtain ⟨old, z⟩ := useBefore h g i (.wk y k) (l.ren Nat.succ)
  have now := useAfter (h := var 0) (b := underOne b) j (.wk y k) (l.ren Nat.succ)
  apply ContextForce.decode r w
  by_cases same : R P (after (sh A) (underOne b) :: checker e A B :: Γ)
      (call (sh a)) (sh (app (app (var 0) (sh a)) (app (lam (sh A) (underOne b)) (sh a))))
  · have s := (valid same).sorts r.ax
    exact ⟨_, .refl, _, .abs (.wk same s) (arrowSort r (.wk z j))⟩
  · refine read r j z (test ?_ i j (one _ _) z (ContextForce.assignmentStep _ _ _ _)
      old now same)
    refine ⟨_, _, rfl, ?_⟩
    change app (app (var 0) (sh a)) _ = app (app ((sh (var 0)).inst (sh a)) (sh a)) _
    rw [inst_ren_succ]
    rfl

theorem universal : (∀ (S : Type u) (P : Spec S), EP P) ↔ Test Universal.Ω none :=
  HeadCall.universal.trans ⟨fun h => necessary ContextForce.rules (HeadCall.fixed.mpr h),
    calls ContextForce.rules⟩

end FrontierResearch.CompatibleSubstitutions.OneHead
