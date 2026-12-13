import FrontierResearch.ExtraArgument.Early.Result
import FrontierResearch.ExtraArgument.Early.Demand
import FrontierResearch.Saturation

namespace FrontierResearch.ExtraArgument.Early
open Tm Regular
open PairWitness (up Answer)
open Literal (T Rr thunk ctx chooser decl box arg pack get action declared project Env Means table W B)
open PairWitness.Controls (Q E spec e q r S)

def cap (Z : T) := pi Rr (up (up Z))
def rigid (Z : T) := app (app (var 1) (arg (cap Z))) thunk
def late (φ : Env) (i : Nat) := pi (W φ (i+1)) (rigid (product φ (i+1)))

private theorem traverse (Z : T) (σ : Nat → T) :
    (arg (cap Z)).sub (lift σ) = arg (cap (Z.sub σ)) := by
  simp only [arg, pack, cap, up, Rr, thunk, sub, sub_ren_succ, lift]
  rfl

private theorem applyTwo (X Y : T) :
    Red (app (app action X) Y) (lam (pi X (result Y)) (rigid (pi X (result Y)))) := by
  refine .trans (.app .beta .refl) (.trans .beta ?_)
  let σ := lift (single X)
  change Red (lam ((Literal.V.sub σ).inst Y)
    (app (app (var 1) (((arg (cap Literal.V)).sub (lift σ)).sub (lift (single Y)))) thunk)) _
  rw [traverse, traverse, ← inst]
  have h : (Literal.V.sub σ).inst Y = pi X (result Y) := by
    change pi ((up X).inst Y) (result Y) = _
    unfold up
    rw [inst_ren_succ]
  rw [h]
  exact .refl

theorem reveal (φ : Env) (g : Means table φ) (i : Nat) : Red (product φ i) (late φ i) := by
  refine .pi .refl (.trans (.app ((Literal.familyStep g (i+1)).ren Nat.succ) .refl) ?_)
  have h := applyTwo (W φ (i+2)) (B φ (i+2))
  refine .trans (.app (h.ren Nat.succ) .refl) (.trans .beta ?_)
  change Red ((ContextStep.underOne (rigid (product φ (i+1)))).inst (var 0)) _
  rw [ContextStep.cancel]
  exact .refl

variable {U V X L : T} {p : S} {φ : Env}

private theorem capRed (d : Red X L) : Red (cap X) (cap L) :=
  .pi .refl ((d.ren Nat.succ).ren Nat.succ)

private theorem capTy (x : R Q ctx X (sort q)) (u : R Q ctx U (sort p)) :
    R Q (U :: ctx) (cap X) E := by
  have s := (valid (Has.start u)).sorts spec.start
  exact .prod s (.wk (.wk x u) s) spec.left

private theorem packed (v : R Q ctx V (sort q)) (u : R Q ctx U (sort p))
    (b : Red V L) (f : R Q (U :: ctx) thunk (cap L)) :
    R Q (U :: ctx) (arg (cap V)) box := by
  have t : R Q (U :: ctx) E E := (valid f).sorts spec.base
  have z := Has.start t
  have a := Has.prod t (.prod z (.wk (.wk t t) z) spec.self) spec.self
  have first := Has.app (B := pi (var 0) E) (Has.start a) (.wk (capTy v u) a)
  have proj := Has.reduce rfl first (.pi ((capRed b).ren Nat.succ) .refl)
  exact .abs (.app (B := E) proj (.wk f a)) (.prod a (.wk t a) spec.self)

theorem rigidTyped (v : R Q ctx V (sort q)) (u : R Q ctx U (sort p))
    (c : Conv V U) (d : Red U X) (x : R Q ctx X (sort q)) :
    R Q (U :: ctx) (rigid V) E := by
  obtain ⟨L, vl, xl⟩ := (c.trans (.red d)).join
  have y := Has.reduce rfl (Has.start u) (d.ren Nat.succ)
  have s := (valid y).sorts spec.start
  have f := Has.reduce rfl (Has.abs (.wk y s) (capTy x u)) (capRed xl)
  have k : R Q ctx (var 0) decl := .start declared
  have ka := Has.app (B := pi (app (var 0) get) E) (.wk k u) (packed v u vl f)
  exact .app (B := E) (.reduce rfl ka (.pi ((project _ _).trans (capRed vl)) .refl)) f

theorem lateTyped (g : Means table φ) (i : Nat) : R Q ctx (late φ i) E :=
  .prod (allR g _) (rigidTyped (both g (i+1)).2 (allR g _)
    (.symm (.red (Literal.expose g (i+1)))) (Literal.expose g (i+1)) (both g _).2) spec.self

theorem forced {m A : T} (u : R Q ctx U (sort p)) (d : Red (rigid V) m)
    (t : R Q (U :: ctx) m A) : ∃ X, Red U X ∧ R Q ctx X (sort q) := by
  obtain ⟨f,a,h,z,eq⟩ := Root.fromApp d
  have fixed : a = thunk := by
    apply z.preserve (Q := fun w => w = thunk) _ rfl
    rintro _ _ rfl b
    cases b with | lam l m => cases l; cases m; rfl
  cases fixed
  rcases eq with rfl | ⟨_,_,rfl,_⟩
  · obtain ⟨_,_,_,w,_⟩ := Pair.appInv t
    exact (demand spec u).mp ⟨_,w⟩
  · have b := Saturation.AtHead.red (.app (.var (i := 1))) h
    cases b

theorem lateCriterion (g : Means table φ) (i : Nat) (u : R Q ctx U (sort p))
    (c : Conv (W φ (i+1)) U) :
    Answer Q ctx (late φ i) U ↔ ∃ X, Red U X ∧ R Q ctx X (sort q) := by
  rw [PairWitness.answer (lateTyped g i) u .nil c]
  constructor
  · rintro ⟨_, _, d, t⟩
    exact forced u d t
  · rintro ⟨_, d, x⟩
    exact ⟨_, e, .refl, rigidTyped (both g (i+1)).2 u
      ((Conv.red (Literal.expose g (i+1))).symm.trans c) d x⟩

theorem lateSelf (g : Means table φ) (i : Nat) : Answer Q ctx (late φ i) (W φ (i+1)) :=
  (lateCriterion g i (allR g _) (.red .refl)).mpr ⟨_,Literal.expose g (i+1),(both g _).2⟩

/-- One stream in one fixed context. Both visits and the early answers
    hold for all indices, with reduction-only sorting at every stage. -/
theorem stream :
    ∃ w : Nat → T, ∀ i,
      R Q ctx (w i) E ∧ Literal.Visit (w i) (w (i+1)) ∧
      ∀ {U p}, R Q ctx U (sort p) → Conv (w (i+1)) U → Answer Q ctx (w i) U := by
  obtain ⟨φ,g⟩ := Literal.built Literal.tableOK
  exact ⟨W φ, fun i => ⟨allR g i, Literal.visit g i, fun h c => (testPasses g i h c).1⟩⟩

theorem compare (g : Means table φ) (i : Nat) (u : R Q ctx U (sort p))
    (c : Conv (W φ (i+1)) U) :
    Red (W φ i) (product φ i) ∧ Red (product φ i) (late φ i) ∧
    Answer Q ctx (W φ i) U ∧ Answer Q ctx (product φ i) U ∧
    (Answer Q ctx (late φ i) U ↔ HeadCall.CanType Q (U :: ctx) thunk) := by
  have h := testPasses g i u c
  exact ⟨Literal.expose g i, reveal φ g i, h.1, h.2,
    (lateCriterion g i u c).trans (demand spec u).symm⟩

/-- Just U:e does not guarantee the last argument can be typed.
    This U is not claimed convertible to a stream domain. -/
theorem noProduct : ¬ HeadCall.CanType Q [E] thunk := by
  have h : R Q [] E E := .ax spec.base
  intro t
  obtain ⟨_, d, x⟩ := (demand spec h).mp t
  cases d.fromSort
  cases Uniqueness.view (Subject.sound x) with
  | ax a c =>
    cases Uniqueness.sortEq c
    cases a

end FrontierResearch.ExtraArgument.Early
