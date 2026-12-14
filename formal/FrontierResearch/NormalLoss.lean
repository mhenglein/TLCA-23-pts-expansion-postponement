import FrontierResearch.PrincipalSupplyFinal

namespace FrontierResearch.NormalLoss
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalTelescope (Tel Supply prod feed skip tail dummy wrap dummySort closedRen check
  checkNF checkSorted)
open NormalReturn (arrRen)
open SingleChange (SomeSort)
open TwoActual (Input Seed pass feedEq)
open ClosedReturn (H identity)
open PrincipalSupply (question spine)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p t : S}
  {A X T U E f g b a d m n : Tm S} {σ τ : Nat → Tm S} {ρ : Nat → Nat} {i j k l : Nat}

def body (e : S) (Z : List (Tm S)) (σ : Nat → Tm S) :=
  app (spine Z σ) (sh (wrap e (spine Z σ)))

def openQ (e : S) (Z : List (Tm S)) (X : Tm S) (σ : Nat → Tm S) :=
  pi (prod Z X) (pi (sh (prod Z (check e X))) (body e Z σ))

def joined (Z : List (Tm S)) (σ : Nat → Tm S) (i : Nat) :=
  if i < Z.length then σ i else var (i-Z.length)

theorem actual (d : Supply P Z [] σ) (l : i < Z.length) : ∃ T, R P [] (σ i) T := by
  induction Z generalizing σ i with
  | nil => cases l
  | cons A Z j =>
    cases i with
    | zero =>
      obtain ⟨_, a, _⟩ := d.get .zero
      exact ⟨_, a⟩
    | succ k => exact j (σ := tail σ) (i := k) d.older (Nat.lt_of_succ_lt_succ l)

theorem read (v : Input P e Z E σ) (a : R P Γ m ((prod Z X).ren ρ)) :
    R P Γ (feed Z σ m) ((X.sub (joined Z σ)).ren ρ) := by
  let τ := fun i => (joined Z σ i).ren ρ
  have g : ∀ i, i < Z.length → σ i = τ i := by
    intro i l
    obtain ⟨_, y⟩ := actual v.args l
    simp [τ, joined, l, closedRen y]
  have d := TwoActual.replaceTail v.tel.valid (ActualIdentity.supplyLonger v.args (valid a)) g
  have w : skip Z τ = fun i => var (S := S) (ρ i) := by
    funext i
    simp [skip, τ, joined, Nat.not_lt.mpr (Nat.le_add_left Z.length i), ren]
  rw [feedEq g, ren_sub]
  exact d.consume (by rw [w, ← ren_as_sub]; exact a)

theorem bodyNF (v : Input P e Z E σ) : NF (body e Z σ) :=
  .app (v.args.neutral 0).1 ((NF.lam NF.sort ((v.args.neutral 0).1.ren _)).ren _)
    (v.args.neutral 0).2

theorem ready (v : Input P e Z E σ) (u : R P (Z ++ [H e]) X (sort e)) (n : NF X)
    (h : SomeSort P [H e] (X.sub (joined Z σ))) : Seed P e (openQ e Z X σ) := by
  obtain ⟨U, _, l, y⟩ := h
  have g := SingleChange.pack v.rules v.tel.valid u
  have w := Has.wk (SingleChange.pack v.rules v.tel.valid (checkSorted v.rules u)) g
  have k := read v (ρ := fun i => (i+1)+1) (X := check e X) (by
    have b := Has.start w
    rw [ren_ren] at b
    exact b)
  rw [NormalTelescope.checkSub] at k
  have a := read v (Has.start g)
  have b := Has.reduce rfl a (l.ren Nat.succ)
  have d := Has.abs (Has.wk b ((valid b).sorts v.rules.ax)) (dummySort v.rules (Has.wk y g))
  have t := Has.wk d w
  have p : Red (check e (X.sub (joined Z σ))) (check e U) := .pi (.pi .refl (l.ren _)) .refl
  have f := Has.reduce rfl k (p.ren _)
  change R P _ _ ((check e U).ren (fun i => (i+1)+1)) at f
  simp only [check, ren, arrRen] at f
  rw [← ren_ren U Nat.succ Nat.succ] at f
  change R P _ _ ((dummy e (U.ren Nat.succ)).ren Nat.succ) at t
  rw [dummy, arrRen] at t
  refine ⟨v.rules, .pi (v.tel.normalProd n)
    (.pi ((v.tel.normalProd (checkNF e n)).ren _) (bodyNF v)), ?_⟩
  exact .prod g (.prod w (.app f t) (v.rules.rule _)) (v.rules.rule _)

open NormalTelescope (lifted)

theorem plug (v : Input P e Z E σ) (u : R P (Z ++ [H e]) X (sort e)) :
    (openQ e Z X σ).inst (identity e) =
    question e Z (X.sub (lifted Z (Tm.single (identity e)))) σ := by
  let τ := Tm.single (identity e)
  have k := instantiate (SingleChange.pack v.rules v.tel.valid (checkSorted v.rules u))
    (ClosedReturn.fixed v.rules).2.2.2
  rw [inst, ActualIdentity.prodSub v.tel.valid, NormalTelescope.checkSub] at k
  have t : (body e Z σ).sub (lift (lift τ)) = body e Z σ := by
    unfold body spine wrap sh
    rw [sub, v.feedSub, sub_ren_succ, sub, sub, sub_ren_succ, v.feedSub]
    rfl
  change (openQ e Z X σ).sub τ = _
  rw [openQ, sub, ActualIdentity.prodSub v.tel.valid, sub, sh, sub_ren_succ,
    ActualIdentity.prodSub v.tel.valid, NormalTelescope.checkSub, t]
  rw [closedRen k]
  rfl

def full (e : S) (Z : List (Tm S)) (E : Tm S) :=
  feed Z var (pass e Z E (var Z.length))

def source (e : S) (Z : List (Tm S)) (E : Tm S) (σ : Nat → Tm S) :=
  openQ e Z (full e Z E) σ

theorem fullTyped (v : Input P e Z E σ) : R P (Z ++ [H e]) (full e Z E) (sort e) := by
  have d := SingleChange.variables v.tel.valid (Tel.nil.valid.extend v.h)
  have x : Lookup (Z ++ [H e]) Z.length (H e) :=
    SingleChange.beforeVars v.h (SingleChange.firstVar v.h []) Z
  exact d.use v.base (v.atVar (d.valid.vars x))

theorem seed (v : Input P e Z E σ) : Seed P e (source e Z E σ) := by
  obtain ⟨n, f⟩ := v.nfPass Z.length
  have d := SingleChange.variables v.tel.valid (Tel.nil.valid.extend v.h)
  refine ready v (fullTyped v) (d.normal n f).1 ⟨_, e, .refl, ?_⟩
  have g : ∀ i, i < Z.length → (var i).sub (joined Z σ) = σ i := by
    intro i l
    simp [sub, joined, l]
  rw [full, NormalTelescope.feedSub, feedEq g, v.passSub, sub,
    show joined Z σ Z.length = var 0 by simp [joined]]
  have w := Tel.nil.valid.extend v.h
  exact (ActualIdentity.supplyLonger v.args w).use v.base
    (v.atVar (w.vars (SingleChange.firstVar v.h [])))

end FrontierResearch.NormalLoss
