import CaptureFrame
import CaptureTrim

/-! Use F z as the marker. It contains the fresh F in the closed
answer and the predicate parameter z in the open body. -/
namespace FrontierResearch.BinderCapture
open Tm Regular
open ExtraArgument.Fixed (NF NonLam Passive)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B C X Y T U V m b n f a : Tm S} {i j : Nat} {s t : S}
  {σ τ : Nat → Tm S} {ρ κ : Nat → Nat}

open ContextStep (sh)
open TwinStream (Head)
open NeutralReflect (Generated)

open NormalTelescope (Rules ClosedSpecializes dummy)
open PredicateBinder (PairData Compare after)
open SingleChange (SomeSort)
open NeutralReflect (Covered)
open HeadDelivery (Reaches Call)
open TwoActual (Six)
variable {e : S} {I L v p₀ : Tm S} {lo : Nat}

open PredicateBinder (base testTy)
open Guard (changeSort)
open NormalTelescope (anywhere closed)
universe w

theorem reindexTagged {Z : Type w} (f : S → Z) (v : Tagged i m) :
    Tagged i (changeSort f m) := by
  induction v with
  | var => exact .var
  | sort => exact .sort
  | app _ _ h k => exact .app h k
  | pi _ _ h k => exact .pi h k
  | lam g _ _ h k =>
    refine .lam ?_ h k
    rcases g with rfl | rfl | ⟨_, rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨_, rfl⟩)

def core (e : S) := changeSort (fun _ : Unit => e) body

theorem coreType (r : Rules P e) : R P [sort e] (core e) (sort e) := by
  have h : R Delay.P [Loop.s] body Loop.s := by
    obtain ⟨_, y⟩ := codomain typed
    exact y
  exact FiniteTable.translate (Q := P) (fun _ : Unit => e) (fun _ => r.ax) (fun _ => r.rule e) h

theorem coreDiverges (e : S) : ¬ PrincipalSupply.WN (core e) := by
  have eq (x : Loop.Term) :
      changeSort (fun _ : S => ()) (changeSort (fun _ : Unit => e) x) = x := by
    induction x <;> simp only [changeSort, *]
  rintro ⟨_, l, x⟩
  have h := Guard.reduces (fun _ : S => ()) l
  rw [core, eq] at h
  exact persistent ⟨_, h, reindexNF _ x⟩

theorem coreTagged (e : S) : Tagged 0 (core e) :=
  reindexTagged _ locked

def observe (e : S) (z : Tm S) :=
  pi (testTy e) ((core e).inst (app (var 0) (sh z)))

theorem observeSort (r : Rules P e) (t : R P Γ m (base e)) :
    R P Γ (observe e m) (sort e) := by
  have h := anywhere (PredicateBinder.testSort r) (valid t)
  have y := Has.start h
  rw [NormalTelescope.closedRen (PredicateBinder.testSort r)] at y
  have v := Has.wk t h
  rw [NormalTelescope.closedRen (PredicateBinder.baseSort r)] at v
  have x : R P (testTy e :: Γ) (app (var 0) (sh m)) (sort e) := .app (B := sort e) y v
  have z : MapTo P .only [sort e] (testTy e :: Γ) (Tm.single (app (var 0) (sh m))) := by
    refine ⟨valid x, ?_⟩
    intro j T k
    cases k with
    | zero => exact x
    | succ q => cases q
  exact .prod h (transport (coreType r) z) (r.rule _)

theorem observeSub (r : Rules P e) (z : Tm S) (σ : Nat → Tm S) :
    (observe e z).sub σ = observe e (z.sub σ) := by
  unfold observe
  rw [sub, closed (PredicateBinder.testSort r), inst, sub_sub]
  exact congrArg (pi _) (NormalTelescope.scope (coreType r) _ _ (by
    rintro (_ | j) l
    · simp only [Tm.single, sub, lift, sh, sub_ren_succ, ren_sub]
    · cases Nat.lt_of_succ_lt_succ l))

theorem passiveArg (x : NF m) : Passive (Tm.single (app (var 0) (sh m))) := by
  rintro (_ | j)
  · exact ⟨.app .var (x.ren _) (by intro _ _ h; cases h), by intro _ _ h; cases h⟩
  · exact ⟨.var, by intro _ _ h; cases h⟩

theorem observeOutside (e : S) (x : NF m) : Outside (observe e m) :=
  protectedBody (coreTagged e) (coreDiverges e) (fun k => k.1 rfl) (passiveArg x)

theorem visibleArg (e : S) (i : Nat) : ¬ Avoid i (observe e (var i)) :=
  fun k => k.2.1.1.2 rfl

theorem fixedArg (h : Trim i (observe e (var i)) m) : m = observe e (var i) := by
  obtain ⟨_, _, rfl, x, y⟩ := h.product (fun g => False.elim (visibleArg _ _ g))
  rw [x.normal (PredicateBinder.normal e).2.2.1,
    fixed (coreTagged e) (passiveArg (m := var i) .var) (fun k => k.2 rfl) y]
  rfl

end FrontierResearch.BinderCapture
