import FrontierResearch.CompatibleSubstitutions.FixedBody
import FrontierResearch.BareResult

namespace FrontierResearch.CompatibleSubstitutions.Nested
open Tm Regular ContextStep ContextInput OneHead HeadCall
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {a V T E A B c L : Tm S} {e s : S}

def eta (e : S) (a : Tm S) := lam (sort e) (app (sh a) (var 0))
def H (e : S) (T : Tm S) := checker e (arrow e T) (sh (arrow e T))
def tag (e : S) (a : Tm S) := app (app (var 0) (sh a)) (sh (eta e a))
def Goal (P : Spec S) (Γ : List (Tm S)) (e : S) (T a : Tm S) :=
  ∃ Y s, Red (tag e a) Y ∧ R P (H e T :: Γ) (arrow e Y) (sort s)

def BelowArrow (P : Spec S) (Γ : List (Tm S)) (e : S) (V : Tm S) :=
  ∃ E s, Red V E ∧ R P Γ (arrow e E) (sort s)

theorem formed (r : Rules P e) (t : R P Γ T (sort e)) :
    R P Γ (H e T) (sort e) := by
  have w := arrowSort r t
  exact prepare r (.prod w (.wk w w) (r.rule _))

theorem etaIntro (r : Rules P e) (v : R P Γ a (arrow e E))
    (w : R P Γ (arrow e E) (sort s)) : R P Γ (eta e a) (arrow e E) :=
  .abs (fresh ((valid v).sorts r.ax) v) w

theorem applyTag (r : Rules P e) (t : R P Γ T (sort e))
    (g : R P Γ a (arrow e V)) (p : Red T V) (l : Red V E)
    (w : R P Γ (arrow e E) (sort s)) :
    R P (H e T :: Γ) (tag e a) (sort e) := by
  have h := formed r t
  have f := Has.start h
  have q : Red (arrow e T) (arrow e E) := .pi .refl ((p.trans l).ren _)
  have v : R P Γ a (arrow e E) := .reduce rfl g (.pi .refl (l.ren _))
  have k : R P (H e T :: Γ) (var 0) (sh (H e E)) :=
    .reduce rfl f ((Red.pi q (.pi (q.ren _) .refl)).ren _)
  have i : R P (H e T :: Γ) (app (var 0) (sh a)) (pi (sh (arrow e E)) (sort e)) := by
    have y := Has.app k (Has.wk v h)
    change R P _ _ (pi (((sh (arrow e E)).ren (under Nat.succ)).inst (sh a)) (sort e)) at y
    rw [← ren_inst, inst_ren_succ] at y
    exact y
  exact .app (B := sort e) i (.wk (etaIntro r v w) h)

theorem readEta {i : Nat} (r : Rules P e) (v : Valid P .only Γ)
    (top : ∀ {n D}, Red (app (var i) c) n → R P Γ n D → Red (arrow e V) D)
    (d : Recover P Γ (eta e (app (var i) c))) : BelowArrow P Γ e V := by
  obtain ⟨_, l, _, y⟩ := d
  obtain ⟨_, _, rfl, k, j⟩ := Root.fromLam l
  cases k.fromSort
  obtain ⟨_, _, _, g, w⟩ := Repair.generation y
  obtain ⟨_, _, z, b, rule⟩ := Pair.form w
  have m := v.sorts r.ax
  have q := j.sub (Tm.single (sort e))
  change Red (app ((sh (app (var i) c)).inst (sort e)) (sort e)) _ at q
  rw [inst_ren_succ] at q
  have y' := instantiate g m
  obtain ⟨_, _, eq, l, _⟩ := ContextForce.rigid q
  rw [← Tm.inst] at eq
  rw [eq] at y'
  obtain ⟨_, _, f, _, t⟩ := Pair.appInv y'
  obtain ⟨_, _, eq, _, d⟩ := (top (.app .refl l) f).pi_inv
  cases eq
  have k := (d.sub _).trans t
  rw [← Tm.inst, inst_ren_succ] at k
  exact ⟨_, _, k, .prod z (.wk (instantiate b m) z) rule⟩

theorem read {i : Nat} (r : Rules P e) (v : Valid P .only Γ)
    (top : ∀ {n D}, Red (app (var i) c) n → R P Γ n D → Red (arrow e V) D)
    (ans : Goal P Γ e T (app (var i) c)) : BelowArrow P Γ e V := by
  obtain ⟨_, _, l, w⟩ := ans
  obtain ⟨_, d⟩ := codomain w
  have t := Thin.drop (valid w) d (m := _) .refl
  rw [Thin.lower] at t
  obtain ⟨_, _, rfl, _, j⟩ := ContextForce.rigid l
  obtain ⟨_, _, _, y, _⟩ := Pair.appInv t
  exact readEta r v top (ContextForce.drop v ⟨_, j, _, y⟩)

theorem exactTag {i : Nat} (r : Rules P e) (t : R P Γ T (sort e))
    (g : R P Γ (app (var i) c) (arrow e V)) (p : Red T V)
    (top : ∀ {n D}, Red (app (var i) c) n → R P Γ n D → Red (arrow e V) D) :
    Goal P Γ e T (app (var i) c) ↔ BelowArrow P Γ e V ∧
      R P (H e T :: Γ) (tag e (app (var i) c)) (sort e) := by
  constructor
  · intro ans
    have b := read r (valid t) top ans
    obtain ⟨_, _, l, w⟩ := b
    exact ⟨⟨_,_,l,w⟩, applyTag r t g p l w⟩
  · rintro ⟨_, y⟩
    exact ⟨_, _, .refl, arrowSort r y⟩

theorem bare (r : Rules P e) (t : R P Γ T (sort e))
    (p : Red T V) (l : Red V E) (b : BareResult.Bare E) :
    BelowArrow P Γ e V :=
  ⟨_,_,l,arrowSort r (b.restore (valid t) (Subject.reduction (Subject.sound t) (p.trans l)))⟩

def G (e : S) (A B : Tm S) := pi A (arrow e B)

theorem formG (r : Rules P e) (u : R P Γ (pi A B) (sort e))
    (b : R P (A :: Γ) B (sort e)) : R P Γ (G e A B) (sort e) := by
  obtain ⟨_, x⟩ := domain u
  exact .prod x (arrowSort r b) (r.rule _)

theorem shiftArrow (e : S) (B : Tm S) :
    sh (arrow e B) = arrow e (sh B) := by
  simp only [arrow, sh, ren, ren_ren]; rfl

theorem instArrow (e : S) (B c : Tm S) :
    (arrow e B).inst c = arrow e (B.inst c) := by
  unfold arrow inst
  simp only [sub, sh, sub_ren_succ]

theorem topG {n D : Tm S} (l : Red (call c) n)
    (d : R P (G e A B :: Γ) n D) : Red (arrow e (sh (B.inst c))) D := by
  have p := principal l d
  rw [instArrow, shiftArrow] at p
  exact p

theorem callG (w : R P Γ (G e A B) (sort e)) (d : R P Γ c L) (p : Red A L) :
    R P (G e A B :: Γ) (call c) (arrow e (sh (B.inst c))) := by
  have f : R P (G e A B :: Γ) (var 0) (pi (sh L) (underOne (arrow e B))) :=
    .reduce rfl (.start w) (.pi (p.ren _) .refl)
  have y := Has.app f (Has.wk d w)
  rw [← ren_inst, instArrow] at y
  rw [← shiftArrow]; exact y


/-- The argument g c has a product assignment without a formation
    premise on that assignment. The only change is in its codomain. -/
def Test (P : Spec S) (e : S) :=
  ∀ {Γ A B c L T}, R P Γ (G e A B) (sort e) → R P Γ T (sort e) →
    R P Γ c L → Red A L → Erasing.One (sh T) (sh (B.inst c)) →
    (¬ Red (B.inst c) T) →
    Goal P (G e A B :: Γ) e (sh T) (call c)

theorem necessary (r : Rules P e) (ep : EP P) : Test P e := by
  intro Γ A B c L T w t d p l _
  have y := Has.wk t w
  have j := Repair.exactSort (Repair.drop (ep _ _ _
    (Subject.reduction (Subject.sound y) l.red)))
  have z := applyTag r y (callG w d p) l.red .refl (arrowSort r j)
  exact ⟨_,_,.refl,arrowSort r z⟩

theorem recover (r : Rules P e) (w : R P Γ (G e A B) (sort e))
    (ans : Goal P (G e A B :: Γ) e (sh T) (call c)) :
    BelowArrow P Γ e (B.inst c) := by
  obtain ⟨_, s, p, g⟩ := read r (valid (Has.start w)) (fun l d => topG l d) ans
  have h := Thin.drop (valid w) g (m := arrow e (B.inst c))
    (by change Red (sh (arrow e _)) _; rw [shiftArrow]; exact .pi .refl (p.ren _))
  have b := p.ren Nat.pred
  rw [Thin.lower] at b

  refine ⟨_, s, b, ?_⟩
  simpa only [arrow, sh, ren, ren_ren, under] using h

theorem argument (u : R P Γ (pi A B) (sort e))
    (g : R P (pi A B :: Γ) (call c) V) : Repair.Infer P Γ c A := by
  obtain ⟨_, _, f, y, _⟩ := Pair.appInv g
  have k : Red (pi (sh A) (underOne B)) _ := Pair.varInv f .zero
  obtain ⟨_, _, eq, l, _⟩ := k.pi_inv
  cases eq
  have t := Thin.drop (valid u) y (m := c) .refl
  have p := l.ren Nat.pred
  rw [Thin.lower] at p
  rw [Thin.lower] at t
  exact ⟨_, p, t⟩

open Universal

theorem sufficient (test : Test Ω none) : OneHead.Test Ω none := by
  intro Γ X U c T V z _ u x t l _ g no
  obtain ⟨A,B,rfl,rfl⟩ := z
  obtain ⟨o, q, _, b, rule⟩ := Pair.form u
  have eq : q = none := by cases q <;> first | rfl | (cases o <;> cases rule)
  cases eq
  have w := formG ContextForce.rules u b
  obtain ⟨_, p, y⟩ := argument u g
  have bad : ¬ Red (B.inst c) T := fun h => no (.reduce rfl g (h.ren _))
  obtain ⟨_, _, i, j⟩ := recover ContextForce.rules w (test w t y p l bad)
  have d := l.red.ren Nat.pred
  rw [Thin.lower, Thin.lower] at d
  exact ⟨_,_,_,.pi (x.red.ren _) .refl,.refl,
    keep ContextForce.rules u t (.reduce rfl g (i.ren _)) (d.trans i) j⟩

theorem criterion : (∀ (S : Type u) (P : Spec S), EP P) ↔ Test Ω none :=
  ⟨fun ep => necessary ContextForce.rules (HeadCall.fixed.mpr (HeadCall.universal.mp ep)),
    fun h => OneHead.universal.mpr (sufficient h)⟩

end FrontierResearch.CompatibleSubstitutions.Nested
