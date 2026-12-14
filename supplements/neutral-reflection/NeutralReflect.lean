import FrontierResearch.LambdaInput
import FrontierResearch.NormalTelescopeNeutral

/-! Reflecting R typings across substitutions by normal neutral terms.
The decoder is a raw substitution. It need not respect any typing. -/
namespace FrontierResearch.NeutralReflect
open Tm Regular
open ExtraArgument.Fixed (NF NonLam Passive)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B C X Y T U V m b n f a : Tm S} {i j : Nat} {s t : S}
  {σ τ : Nat → Tm S} {ρ κ : Nat → Nat}

/-- A change of variable names preserving lookups in both directions on its image. -/
structure Insert (Γ Δ : List (Tm S)) (ρ : Nat → Nat) : Prop where
  keep : ∀ {i X}, Lookup Γ i X → Lookup Δ (ρ i) (X.ren ρ)
  find : ∀ {i U}, Lookup Δ (ρ i) U → ∃ X, Lookup Γ i X ∧ U = X.ren ρ

theorem Insert.same : Insert Γ Γ id := by
  refine ⟨?_, ?_⟩
  · intro i X k
    rwa [Spines.renId]
  · intro i U k
    exact ⟨_, k, (Spines.renId U).symm⟩

theorem Insert.tail (g : Insert (A :: Γ) Δ ρ) :
    Insert Γ Δ (fun i => ρ (i+1)) := by
  refine ⟨?_, ?_⟩
  · intro i X k
    simpa only [ren_ren] using g.keep (.succ k)
  · intro i U k
    obtain ⟨_, l, rfl⟩ := g.find (i := i+1) k
    cases l with
    | succ h => exact ⟨_, h, ren_ren ..⟩

theorem shifted (X : Tm S) (ρ : Nat → Nat) :
    (X.ren Nat.succ).ren (under ρ) = (X.ren ρ).ren Nat.succ := by
  rw [ren_ren, ren_ren]; rfl

theorem Insert.extend (g : Insert Γ Δ ρ) : Insert (A :: Γ) (A.ren ρ :: Δ) (under ρ) := by
  refine ⟨?_, ?_⟩
  · intro i X k
    cases k with
    | zero => rw [shifted]; exact .zero
    | succ h => rw [shifted]; exact .succ (g.keep h)
  · rintro (_ | i) U k
    · change Lookup _ 0 U at k
      cases k
      exact ⟨_, .zero, (shifted ..).symm⟩
    · change Lookup _ (ρ i + 1) U at k
      cases k with
      | succ h =>
        obtain ⟨_, x, rfl⟩ := g.find h
        exact ⟨_, .succ x, (shifted ..).symm⟩

theorem Insert.move (g : Insert Γ Δ ρ) (v : Valid P .only Δ) (h : R P Γ m T) :
    R P Δ (m.ren ρ) (T.ren ρ) := by
  rw [ren_as_sub, ren_as_sub]
  apply transport h
  refine ⟨v, ?_⟩
  intro i X x
  rw [← ren_as_sub]
  exact v.vars (g.keep x)

/-- Every surviving untyped image reduces to its original variable. -/
def Decoder (σ τ : Nat → Tm S) := ∀ i, Red ((σ i).sub τ) (var i)

theorem Decoder.underBinder (c : Decoder σ τ) : Decoder (lift σ) (lift τ) := by
  rintro (_ | i)
  · exact .refl
  · simp only [lift, sub_ren_succ]
    exact (c i).ren Nat.succ

theorem Decoder.undo (c : Decoder σ τ) (m : Tm S) : Red ((m.sub σ).sub τ) m := by
  induction m generalizing σ τ with
  | var i => exact c i
  | sort => exact .refl
  | app _ _ l r => exact .app (l c) (r c)
  | lam _ _ l r => exact .lam (l c) (r c.underBinder)
  | pi _ _ l r => exact .pi (l c) (r c.underBinder)

theorem Decoder.reflect (c : Decoder σ τ) (d : Conv (m.sub σ) (n.sub σ)) : Conv m n :=
  .trans (.symm (.red (c.undo m))) (.trans (convSub d τ) (.red (c.undo n)))

theorem Decoder.sort (c : Decoder σ τ) (d : m.sub σ = sort s) : m = sort s := by
  have l := c.undo m
  rw [d] at l
  exact l.fromSort

theorem Decoder.pi (c : Decoder σ τ) (d : m.sub σ = pi A B) :
    ∃ X Y, m = Tm.pi X Y ∧ X.sub σ = A ∧ Y.sub (lift σ) = B := by
  have l := c.undo m
  rw [d] at l
  obtain ⟨X, Y, rfl, _, _⟩ := l.pi_inv
  exact ⟨_, _, rfl, (Tm.pi.inj d).1, (Tm.pi.inj d).2⟩

theorem pull (p : Passive σ) (d : Red (m.sub σ) T) :
    ∃ U, Red m U ∧ U.sub σ = T := by
  apply d.preserve (Q := fun t => ∃ U, Red m U ∧ U.sub σ = t) _ ⟨_, .refl, rfl⟩
  rintro _ _ ⟨W, r, rfl⟩ z
  obtain ⟨_, w, rfl⟩ := StationaryArgument.pull W
    (fun i => StationaryArgument.ofNormal (p i).1 (p i).2) z
  exact ⟨_, r.trans w.red, rfl⟩

/-- Each R assignment of a substituted variable must reduce *from*
its original lookup after substitution. Test also after inserting binders. -/
structure Map (P : Spec S) (Γ Δ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  passive : Passive σ
  decoder : ∃ τ, Decoder σ τ
  bound : ∀ {Ξ ρ i U}, Insert Δ Ξ ρ → R P Ξ ((σ i).ren ρ) U →
    ∃ X, Lookup Γ i X ∧ Red ((X.sub σ).ren ρ) U

theorem Map.extend (h : Map P Γ Δ σ) : Map P (A :: Γ) (A.sub σ :: Δ) (lift σ) := by
  obtain ⟨τ, c⟩ := h.decoder
  refine ⟨h.passive.lifted, ⟨_, c.underBinder⟩, ?_⟩
  rintro Ξ ρ (_ | i) U g u
  · refine ⟨_, .zero, ?_⟩
    rw [sub_ren_succ]
    exact Pair.varInv u (g.keep .zero)
  · change R P Ξ (((σ i).ren Nat.succ).ren ρ) U at u
    rw [ren_ren] at u
    obtain ⟨X, x, l⟩ := h.bound g.tail u
    refine ⟨_, .succ x, ?_⟩
    rw [sub_ren_succ, ren_ren]
    exact l

theorem Map.variable (h : Map P Γ Δ σ) (u : R P Δ (σ i) U) :
    ∃ X, X.sub σ = U ∧ ∀ (_ : Valid P .only Γ), R P Γ (var i) X := by
  obtain ⟨A, k, l⟩ := h.bound (i := i) Insert.same (by rwa [Spines.renId])
  rw [Spines.renId] at l
  obtain ⟨X, d, rfl⟩ := pull h.passive l
  exact ⟨_, rfl, fun v => .reduce rfl (v.vars k) d⟩

/-- First pull back the assignment. Building the R proof can wait until
the source context is known valid. This order matters at abstraction. -/
theorem reconstruct (d : R P Ξ n U) (g : Insert Ξ Δ ρ) (v : Valid P .only Δ)
    (h : Map P Γ Δ σ) (e : m.sub σ = n.ren ρ) :
    ∃ T, T.sub σ = U.ren ρ ∧ ∀ (_ : Valid P .only Γ), R P Γ m T := by
  induction d generalizing Γ Δ σ ρ m with
  | ax x =>
    obtain ⟨_, c⟩ := h.decoder
    have k := c.sort e
    subst m
    exact ⟨_, rfl, fun w => w.sorts x⟩
  | start x =>
    cases m with
    | var i =>
      apply h.variable
      rw [show σ i = _ from e]
      exact g.move v (.start x)
    | _ => cases e
  | wk _ _ l _ =>
    rw [ren_ren] at e ⊢
    exact l g.tail v h e
  | @prod _ L _ _ _ _ da _ rule l r =>
    obtain ⟨_, c⟩ := h.decoder
    obtain ⟨A, B, rfl, ea, eb⟩ := c.pi e
    obtain ⟨_, ex, fa⟩ := l g v h ea
    have z := c.sort ex
    subst_vars
    have va := v.extend (g.move v da)
    rw [← ea] at va
    have g' := g.extend (A := L)
    rw [← ea] at g'
    obtain ⟨_, ey, fb⟩ := r g' va h.extend eb
    have z := c.underBinder.sort ey
    subst_vars
    exact ⟨_, rfl, fun w => .prod (fa w) (fb (w.extend (fa w))) rule⟩
  | @abs _ L _ _ _ db dp l r =>
    cases m with
    | var i =>
      apply h.variable
      rw [show σ i = _ from e]
      exact g.move v (.abs db dp)
    | lam A b =>
      obtain ⟨ea, eb⟩ := Tm.lam.inj e
      obtain ⟨_, da⟩ := domain dp
      have va := v.extend (g.move v da)
      rw [← ea] at va
      have g' := g.extend (A := L)
      rw [← ea] at g'
      obtain ⟨B, eq, body⟩ := l g' va h.extend eb
      have eqp := congr (congrArg Tm.pi ea) eq
      change (pi A B).sub σ = _ at eqp
      obtain ⟨_, ep, form⟩ := r g v h eqp
      obtain ⟨_, c⟩ := h.decoder
      have z := c.sort ep
      subst_vars
      refine ⟨_, eqp, ?_⟩
      intro w
      obtain ⟨_, u⟩ := domain (form w)
      exact .abs (body (w.extend u)) (form w)
    | _ => cases e
  | app df da l r =>
    cases m with
    | var i =>
      apply h.variable
      rw [show σ i = _ from e]
      exact g.move v (.app df da)
    | app f a =>
      obtain ⟨ef, ea⟩ := Tm.app.inj e
      obtain ⟨_, x, funTy⟩ := l g v h ef
      obtain ⟨T, y, argTy⟩ := r g v h ea
      obtain ⟨_, c⟩ := h.decoder
      obtain ⟨A, B, rfl, u, p⟩ := c.pi x
      have j : Conv T A := c.reflect (.red (by rw [y, u]; exact .refl))
      refine ⟨B.inst a, ?_, fun w => NormalTelescope.applyConv (funTy w) (argTy w) j⟩
      rw [sub_inst, ren_inst, p, ea]
    | _ => cases e
  | reduce _ _ k l =>
    obtain ⟨A, eq, f⟩ := l g v h e
    have u := k.ren ρ
    rw [← eq] at u
    obtain ⟨B, y, z⟩ := pull h.passive u
    exact ⟨_, z, fun w => .reduce rfl (f w) y⟩
  | conv bad => cases bad

theorem reflect (h : Map P Γ Δ σ) (v : Valid P .only Γ) (d : R P Δ (m.sub σ) U) :
    ∃ T, T.sub σ = U ∧ R P Γ m T := by
  obtain ⟨T, e, b⟩ := reconstruct d Insert.same (valid d) h
    (Spines.renId (m.sub σ)).symm
  rw [Spines.renId] at e
  exact ⟨_, e, b v⟩

theorem reflectSort (h : Map P Γ Δ σ) (v : Valid P .only Γ) (d : R P Δ (m.sub σ) (sort s)) :
    R P Γ m (sort s) := by
  obtain ⟨_, c⟩ := h.decoder
  obtain ⟨_, eq, u⟩ := reflect h v d
  rwa [c.sort eq] at u

theorem reflectCone (h : Map P Γ Δ σ) (v : Valid P .only Γ)
    (p : Red (m.sub σ) n) (d : R P Δ n (sort s)) :
    ∃ V, Red m V ∧ V.sub σ = n ∧ R P Γ V (sort s) := by
  obtain ⟨_, l, rfl⟩ := pull h.passive p
  exact ⟨_, l, rfl, reflectSort h v d⟩

theorem reflectCofinal (h : Map P Γ Δ σ) (v : Valid P .only Γ)
    (u : LambdaInput.Cofinal P Δ (m.sub σ)) : LambdaInput.Cofinal P Γ m := by
  intro n k
  obtain ⟨_, _, l, y⟩ := u (k.sub σ)
  obtain ⟨_, b, _, x⟩ := reflectCone h v l y
  exact ⟨_, _, b, x⟩

theorem Map.same : Map P Γ Γ var := by
  refine ⟨fun i => ⟨.var, by intro _ _ l; cases l⟩, ⟨var, fun _ => .refl⟩, ?_⟩
  intro Ξ ρ i U g u
  have x := Uniqueness.view (Subject.sound u)
  change Uniqueness.View P Ξ (var (ρ i)) U at x
  cases x with
  | varAt l _ =>
    obtain ⟨_, w, rfl⟩ := g.find l
    exact ⟨_, w, by rw [sub_id]; exact Pair.varInv u l⟩

end FrontierResearch.NeutralReflect
