import FrontierResearch.ExtraArgument.Literal.Seed

/-!
Specialize the open family using the three-sort table. The first
argument packs the type r → V together with λd:r.y, as in issue 68.
-/
namespace FrontierResearch.ExtraArgument.Literal
open Tm Regular Uniqueness
open PairWitness (up)
open PairWitness.Controls (Q S e q r E spec)
abbrev T := Tm S

def Rr : T := sort r
def chooser := pi E (pi (var 0) E)
def get := lam E (lam (var 0) (var 1))
def box := pi chooser E
def decl := pi box (pi (app (var 0) get) E)
def ctx := [decl]
def pack (A u : T) := lam chooser (app (app (var 0) (up A)) (up u))

variable {Γ : List T} {A u : T}

private theorem choiceTy (v : Valid Q .only Γ) : R Q Γ chooser E := by
  have t : R Q Γ E E := v.sorts spec.base
  have z := Has.start t
  exact .prod t (.prod z (.wk (.wk t t) z) spec.self) spec.self

private theorem getTy (v : Valid Q .only Γ) : R Q Γ get chooser := by
  have t : R Q Γ E E := v.sorts spec.base
  have z := Has.start t
  exact .abs (.abs (.wk z z) (.prod z (.wk (.wk t t) z) spec.self)) (choiceTy v)

theorem declared : R Q [] decl E := by
  have t : R Q [] E E := .ax spec.base
  have b : R Q [] box E := .prod (choiceTy (valid t)) (.wk t (choiceTy (valid t))) spec.self
  have x := Has.start b
  have a := Has.app (B := E) x (getTy (valid x))
  exact .prod b (.prod a (.wk (.wk t b) a) spec.self) spec.self

private theorem packed (a : R Q Γ A E) (d : R Q Γ u A) :
    R Q Γ (pack A u) box := by
  have t := choiceTy (valid a)
  have b := Has.start t
  have f := Has.app (B := pi (var 0) E) b (.wk a t)
  exact .abs (.app (B := E) f (.wk d t)) (.prod t ((valid b).sorts spec.base) spec.self)

theorem project (A u : T) : Red (app (pack A u) get) A := by
  refine Red.trans .beta ?_
  change Red (app (app get ((up A).inst get)) ((up u).inst get)) _
  unfold up
  rw [inst_ren_succ, inst_ren_succ]
  refine Red.trans (.app .beta .refl) (.trans .beta ?_)
  change Red ((A.ren Nat.succ).inst u) A
  rw [inst_ren_succ]
  exact .refl

def family : T := pi (var 0) E
def V : T := pi (var 1) (app (var 1) (var 0))
def thunk : T := lam Rr (var 1)
def arg (A : T) := pack A thunk
def actionTy := pi E (pi family (pi V E))
def action := lam E (lam family (lam V
  (app (app (var 3) (arg (pi Rr (up (up V))))) thunk)))

theorem actionTyped : R Q ctx action actionTy := by
  have k : R Q ctx (var 0) decl := .start declared
  have t : R Q ctx E E := (valid k).sorts spec.base
  have x := Has.start t
  have a : R Q (E :: ctx) family E := .prod x ((valid (Has.start x)).sorts spec.base) spec.self
  have b := Has.start a
  have w := Has.wk x a
  have u := Has.app (B := E) (Has.wk b w) (Has.start w)
  have p : R Q (family :: E :: ctx) V E := .prod w u spec.self
  have z := Has.prod w u spec.other
  have l := (valid (Has.start p)).sorts spec.start
  have v := Has.prod l (.wk (.wk z p) l) spec.left
  have f := Has.abs (.wk (Has.start p) l) v
  have ka := Has.app (B := pi (app (var 0) get) E)
    (.wk (.wk (.wk k t) a) p) (packed v f)
  have last := Has.app (B := E) (Has.reduce rfl ka (.pi (project _ _) .refl)) f
  have ty := Has.prod p ((valid last).sorts spec.base) spec.self
  have ty' := Has.prod a ty spec.self
  exact .abs (.abs (.abs last ty) ty') (.prod t ty' spec.self)

/-- The argument really refers to y even modulo β. This is raw observation. -/
theorem dependent (A Z : T) : ¬ Conv (arg A) (up Z) := by
  let snd : T := lam E (lam (var 0) (var 0))
  let obs (m : T) := app (app m snd) E
  have observe : Red (obs (arg A)) (var 0) := by
    refine .trans (.app .beta .refl) ?_
    refine .trans (.app (.app .beta .refl) .refl) (.trans (.app .beta .refl) ?_)
    change Red (app ((thunk.ren Nat.succ).inst snd) E) _
    rw [inst_ren_succ]
    exact .beta
  intro c
  obtain ⟨_, p, w⟩ := c.join
  have eq : Conv (var 0) (obs (up Z)) :=
    (Conv.red observe).symm.trans (.trans (.red (.app (.app p .refl) .refl))
      (.symm (.red (.app (.app w .refl) .refl))))
  let ρ : Nat → Nat := fun i => if i = 0 then 1 else i
  have h := Spines.convRen eq ρ
  have fixed : (obs (up Z)).ren ρ = obs (up Z) := by
    unfold obs up
    rw [ren, ren, ren_ren]
    rfl
  rw [fixed] at h
  obtain ⟨_, x, y⟩ := (eq.trans h.symm).join
  have rigid {i : Nat} {t : T} (z : Red (var i) t) : t = var i :=
    z.preserve (Q := fun b => b = var i) (by rintro _ _ rfl g; cases g; rfl) rfl
  cases rigid x
  cases rigid y

private theorem packSub (A : T) (σ : Nat → T) (h : σ 0 = var 0) : (arg A).sub σ = arg (A.sub σ) := by
  simp only [arg, pack, up, sub, sub_ren_succ, thunk, lift, h]
  rfl

/-- Under y, the lifted action gets T, B and y. -/
theorem fire (X Y : T) :
    ∃ A, Red (app (app (app (up action) X) Y) (var 0))
      (app (app (var 1) (arg A)) (lam (sort r) (var 1))) := by
  let B := (pi Rr (up (up V))).ren (under (under (under Nat.succ)))
  let σ := lift (lift (single X))
  let τ := lift (single Y)
  refine ⟨((B.sub σ).sub τ).inst (var 0), ?_⟩
  refine .trans (.app (.app .beta .refl) .refl) (.trans (.app .beta .refl) (.trans .beta ?_))
  change Red (app (app (var 1) ((((arg B).sub σ).sub τ).inst (var 0))) thunk) _
  rw [inst, packSub _ σ rfl, packSub _ τ rfl, packSub _ (single (var 0)) rfl]
  exact .refl

/-- Negative control. A bare variable X:e cannot replace V above. -/
theorem bare {Z : T} : ¬ D Q [E] (pi Rr (var 1)) Z := by
  intro d
  cases view d with
  | prod u v w _ =>
    cases view u with
    | ax g c =>
      cases sortEq c
      have h := spec.force (by rw [← spec.only g]; exact w)
      cases view v with
      | varAt l c =>
        cases lookupEq l (.succ .zero)
        cases sortEq c
        cases h

end FrontierResearch.ExtraArgument.Literal
