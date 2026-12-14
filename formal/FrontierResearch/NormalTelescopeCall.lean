import FrontierResearch.NormalTelescopeBody

namespace FrontierResearch.NormalTelescope
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}
open NormalReturn (arr arrRen)

open HeadCall (CanType)

theorem absLambda (Z : List (Tm S)) (m : Tm S) (h : ∃ A b, m = lam A b) :
    ∃ A b, abs Z m = lam A b := by
  induction Z generalizing m with
  | nil => exact h
  | cons _ _ i => exact i _ ⟨_, _, rfl⟩

/-- With the checker supplied, a single normal lambda call tests
    whether a normal subject can be wrapped by an unused binder. -/
theorem call (r : Rules P e) (test : Test P e) (z : Tel P Z)
    (w : R P Z E (sort e)) (ne : NF E) (d : Supply P Z Γ σ)
    (x : R P Γ m T) (v : NF m) (c : Conv T (E.sub σ))
    (y : R P Γ g (check e (E.sub σ))) (ng : NF g) (l : NonLam g) :
    ∃ s, R P Γ (app g (wrap e m)) (sort s) := by
  let D := target e E
  let L := prod Z D
  let u := abs Z (body e E)
  let M := app (app (feed Z (fun i => sh (σ i)) (var 0)) (sh m)) (sh g)
  have t := targetSorted r w
  have p : R P [] L (sort e) := closeProd r z t
  have j : R P [] u L := closeAbs r z (bodyTyped r w) t
  have np : NF L := z.normalProd (targetNF e ne)
  have nj : NF u := z.normalAbs (bodyNF e ne)
  have a := anywhere p d.valid
  have b : R P (L :: Γ) (var 0) L := by
    have h := Has.start a
    rw [closedRen p] at h
    exact h
  have d' := d.up a
  have f := d'.use p b
  have eq : E.sub (fun i => sh (σ i)) = sh (E.sub σ) := (ren_sub _ _ _).symm
  unfold D at f
  rw [targetSub, eq] at f
  have k := applyConv f (.wk x a) (Spines.convRen c Nat.succ)
  unfold target arr at k
  rw [inst_ren_succ] at k
  have g' := Has.wk y a
  rw [checkRen] at g'
  have m' : R P (L :: Γ) M (sort e) := .app k g'
  have lamTy : R P Γ (lam L M) (arr L (sort e)) :=
    .abs m' (.prod a (.wk (d.valid.sorts r.ax) a) (r.rule _))
  obtain ⟨nf, no⟩ := d'.neutral 0
  have n : NF M :=
    .app (.app nf (v.ren _) no) (ng.ren _) (by intro _ _ h; cases h)
  have uβ := beta Z σ (body e E)
  rw [closed j, bodySub] at uβ
  have step : Red (app (lam L M) u) (app g (wrap e m)) := by
    apply Red.beta.trans
    unfold M inst
    rw [sub, sub, feedSub, sub, single]
    have arg : (fun i => (sh (σ i)).sub (single u)) = σ := by
      funext i; exact inst_ren_succ _ _
    rw [arg, ← inst, inst_ren_succ, ← inst, inst_ren_succ]
    exact (Red.app (.app uβ .refl) .refl).trans (compute _ _ _ _)
  exact test p j np nj (absLambda _ _ ⟨_, _, rfl⟩) lamTy (.lam np n) step
    (.app ng (.lam .sort (v.ren _)) l)

/-- Only two subjects are needed. In the first alternative the
    supplied parameters are closed. In the second they specialize the
    normal type to the sorted precursor of the five-node test. -/
def Sample (P : Spec S) (e : S) (Z Γ : List (Tm S)) (E : Tm S)
    (σ : Nat → Tm S) (m : Tm S) :=
  (∃ τ, Γ = [prod Z E] ∧ Supply P Z [] τ ∧ σ = (fun i => sh (τ i)) ∧
    m = feed Z σ (var 0)) ∨
  (∃ Δ A b a I, Γ = PairWitness.hide e A b a :: Δ ∧
    R P Δ (PairWitness.hide e A b a) (sort e) ∧ R P Δ I (sort e) ∧
    Erasing.One I (b.inst a) ∧ Red (E.sub σ) (sh I) ∧ m = app (var 0) (sort e))

def output (e : S) (Z : List (Tm S)) (σ : Nat → Tm S) (m : Tm S) :=
  app (feed Z (fun i => sh (σ i)) (var 0)) (wrap e (sh m))

def Family (P : Spec S) (e : S) :=
  ∀ {Z Γ E σ m T}, Tel P Z → R P Z E (sort e) → NF E → Supply P Z Γ σ →
    R P Γ m T → NF m → Conv T (E.sub σ) → Sample P e Z Γ E σ m →
    ∃ s, R P (prod Z (check e E) :: Γ) (output e Z σ m) (sort s)

theorem family (r : Rules P e) (test : Test P e) : Family P e := by
  intro Z Γ E σ m T z w ne d x v c _
  have p := closeProd r z (checkSorted r w)
  have k := anywhere p d.valid
  have q := Has.start k
  rw [closedRen p] at q
  have h := (d.up k).use p q
  rw [checkSub] at h
  obtain ⟨nf, l⟩ := (d.up k).neutral 0
  have u := Spines.convRen c Nat.succ
  rw [ren_sub] at u
  exact call r test z w ne (d.up k) (.wk x k) (v.ren _) u h nf l

/-- Removing the checker leaves precisely the original subject. -/
theorem wrapTyped (test : Family P e) (z : Tel P Z)
    (w : R P Z E (sort e)) (ne : NF E) (d : Supply P Z Γ σ)
    (x : R P Γ m T) (v : NF m) (c : Conv T (E.sub σ)) (shape : Sample P e Z Γ E σ m) :
    CanType P Γ (wrap e m) := by
  obtain ⟨_, out⟩ := test z w ne d x v c shape
  unfold output at out
  obtain ⟨_, _, _, y, _⟩ := Pair.appInv out
  rw [← wrapRen] at y
  have j := Thin.drop d.valid y (m := wrap e m) .refl
  rw [Thin.lower] at j
  exact ⟨_, j⟩

end FrontierResearch.NormalTelescope
