import FrontierResearch.ExtraArgument.Visits

/-!
The three-sort table of #62. Pack the whole type of the last argument.
One fixed declaration permits arbitrarily many consecutive r visits.
-/
namespace FrontierResearch.ExtraArgument.Mixed
open Tm Regular Uniqueness

inductive S where
  | e | q | r
open S
inductive Ax : S → S → Prop where
  | ee : Ax e e
  | rr : Ax r r
inductive Rule : S → S → S → Prop where
  | ee : Rule e e e
  | eq : Rule e e q
  | qe : Rule q e e
  | rq : Rule r q e

def table : Spec S := ⟨Ax, Rule⟩
abbrev T := Tm S
def E : T := sort e
def Rr : T := sort r

/-- Directly replacing ★ by r in the last annotation of the plain
    example cannot work. Even the proposed declaration is ill-formed. -/
theorem badDeclaration {Γ : List T} {V : T} :
    ¬ D table Γ (pi E (pi (pi Rr (var 1)) E)) V := by
  intro d
  obtain ⟨_, k⟩ := codomain d
  obtain ⟨_, f⟩ := domain k
  cases view f with
  | prod u v w _ =>
    cases view u with
    | ax g z =>
      cases g
      cases sortEq z
      cases w
      cases view v with
      | varAt l c =>
        cases lookupEq l (.succ .zero)
        cases sortEq c

-- chooser = ΠA:e. A → e. The first projection returns the supplied type A.
def chooser := pi E (pi (var 0) E)
def get := lam E (lam (var 0) (var 1))
def box := pi chooser E
def decl := pi box (pi (app (var 0) get) E)
def ctx := [decl]
def pack (A u : T) := lam chooser (app (app (var 0) (A.ren Nat.succ)) (u.ren Nat.succ))

variable {Γ : List T} {A X L u : T} {j : Nat}

private theorem choiceTy (v : Valid table .only Γ) : R table Γ chooser E := by
  have t : R table Γ E E := v.sorts Ax.ee
  have z := Has.start t
  exact .prod t (.prod z (.wk (.wk t t) z) Rule.ee) Rule.ee

private theorem getTy (v : Valid table .only Γ) : R table Γ get chooser := by
  have t : R table Γ E E := v.sorts Ax.ee
  have z := Has.start t
  exact .abs (.abs (.wk z z) (.prod z (.wk (.wk t t) z) Rule.ee)) (choiceTy v)

theorem declared : R table [] decl E := by
  have t : R table [] E E := .ax Ax.ee
  have b : R table [] box E := .prod (choiceTy (valid t)) (.wk t (choiceTy (valid t))) Rule.ee
  have x := Has.start b
  have a := Has.app (B := E) x (getTy (valid x))
  exact .prod b (.prod a (.wk (.wk t b) a) Rule.ee) Rule.ee

private theorem packed (a : R table Γ A E) (d : R table Γ u A) :
    R table Γ (pack A u) box := by
  have t := choiceTy (valid a)
  have b := Has.start t
  have f := Has.app (B := pi (var 0) E) b (.wk a t)
  exact .abs (.app (B := E) f (.wk d t)) (.prod t ((valid b).sorts Ax.ee) Rule.ee)

theorem project (A u : T) : Red (app (pack A u) get) A := by
  refine Red.trans .beta ?_
  change Red (app (app get ((A.ren Nat.succ).inst get)) ((u.ren Nat.succ).inst get)) _
  rw [inst_ren_succ, inst_ren_succ]
  refine Red.trans (.app .beta .refl) (.trans .beta ?_)
  change Red ((A.ren Nat.succ).inst u) A
  rw [inst_ren_succ]
  exact .refl

def arg (L X : T) := pack (pi L ((X.ren Nat.succ).ren Nat.succ)) (lam L (var 1))
def layer (j : Nat) (L X : T) := pi X (app (app (var (j+1)) (arg L X)) (lam L (var 1)))

/-- The code for the visit contains y in a position from which an untyped
    observer can extract it. This is only a test of raw conversion. -/
theorem dependent (L X V : T) : ¬ Conv (arg L X) (V.ren Nat.succ) := by
  let snd : T := lam E (lam (var 0) (var 0))
  let read (m : T) := app (app m snd) E
  have observe : Red (read (arg L X)) (var 0) := by
    refine Red.trans (.app .beta .refl) ?_
    refine Red.trans (.app (.app .beta .refl) .refl) (.trans (.app .beta .refl) ?_)
    change Red (app (((lam L (var 1)).ren Nat.succ).inst snd) E) _
    rw [inst_ren_succ]
    exact .beta
  intro c
  obtain ⟨_, p, q⟩ := c.join
  have eq : Conv (var 0) (read (V.ren Nat.succ)) :=
    (Conv.red observe).symm.trans (.trans (.red (.app (.app p .refl) .refl))
      (.symm (.red (.app (.app q .refl) .refl))))
  let ρ : Nat → Nat := fun i => if i = 0 then 1 else i
  have h := Spines.convRen eq ρ
  have fixed : (read (V.ren Nat.succ)).ren ρ = read (V.ren Nat.succ) := by
    unfold read
    rw [ren, ren, ren_ren]
    rfl
  rw [fixed] at h
  obtain ⟨_, x, y⟩ := (eq.trans h.symm).join
  have rigid {i : Nat} {t : T} (r : Red (var i) t) : t = var i :=
    r.preserve (Q := fun z => z = var i) (by rintro _ _ rfl g; cases g; rfl) rfl
  cases rigid x
  cases rigid y

def Both (Γ : List T) (X : T) := R table Γ X E ∧ R table Γ X (sort q)

private theorem grow {s t : S} (k : R table Γ (var j) decl) (x : R table Γ X E)
    (z : R table Γ X (sort t)) (l : R table (X :: Γ) L (sort s)) (w : Rule s t e) :
    Both Γ (layer j L X) := by
  have v := Has.prod l (.wk (.wk z x) l) w
  have f := Has.abs (.wk (Has.start x) l) v
  have g := Has.app (B := pi (app (var 0) get) E) (.wk k x) (packed v f)
  have b := Has.app (B := E) (.reduce rfl g (.pi (project _ _) .refl)) f
  exact ⟨.prod x b Rule.ee, .prod x b Rule.eq⟩

theorem active (k : R table Γ (var j) decl) (x : R table Γ X E) :
    Both Γ (layer j E X) :=
  grow k x x ((valid (Has.start x)).sorts Ax.ee) Rule.ee

def wrap (j : Nat) (X : T) : Nat → T
  | 0 => X
  | n+1 => layer j Rr (wrap j X n)

theorem wrapTyped (k : R table Γ (var j) decl) (x : Both Γ X) (n : Nat) :
    Both Γ (wrap j X n) := by
  induction n with
  | zero => exact x
  | succ n ih =>
    exact grow k ih.1 ih.2 ((valid (Has.start ih.1)).sorts Ax.rr) Rule.rq

def tower (n : Nat) := wrap 0 (pi E E) n

theorem both (n : Nat) : Both ctx (tower n) := by
  have k : R table ctx (var 0) decl := .start declared
  have t : R table ctx E E := (valid k).sorts Ax.ee
  exact wrapTyped k ⟨.prod t (.wk t t) Rule.ee, .prod t (.wk t t) Rule.eq⟩ n

/-- The context, head and annotation are fixed before choosing n. -/
theorem many (n : Nat) :
    ∃ U : Nat → T, (∀ i, Both ctx (U i)) ∧ ∀ i, i < n →
      ∃ a, Visit 1 a Rr (U (i+1)) (U i) ∧ ∀ V : T, ¬ Conv a (V.ren Nat.succ) := by
  refine ⟨fun i => tower (n-i), fun _ => both _, fun i h => ?_⟩
  dsimp only
  rw [show n-i = n-(i+1)+1 by omega]
  exact ⟨arg Rr (tower (n-(i+1))), .refl, dependent _ _⟩

end FrontierResearch.ExtraArgument.Mixed
