import FrontierResearch.NormalTelescopeSpecialization

namespace FrontierResearch.NormalTelescope
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}
open NormalReturn (arr arrRen)

/-- A list of extra parameters with closed normal actuals. -/
structure Params (P : Spec S) where
  ctx : List (Tm S)
  sub : Nat → Tm S
  tel : Tel P ctx
  args : Supply P ctx [] sub

variable {w v u : Params P} {ψ : Nat → Nat}

/-- Renaming the previously introduced parameters does not change
    the actuals. New parameters may be inserted before local binders. -/
structure Later (w v : Params P) (ρ : Nat → Nat) : Prop where
  wk : ∀ {m T}, R P w.ctx m T → R P v.ctx (m.ren ρ) (T.ren ρ)
  keep : ∀ i, v.sub (ρ i) = w.sub i

theorem Later.same (w : Params P) : Later w w id where
  wk x := by simpa only [Spines.renId] using x
  keep _ := rfl

theorem Later.thenDo (h : Later w v ρ) (j : Later v u ψ) : Later w u (ψ ∘ ρ) where
  wk x := by simpa only [ren_ren, Function.comp_def] using j.wk (h.wk x)
  keep i := by simp only [Function.comp_apply, j.keep, h.keep]

def add (a : Tm S) (σ : Nat → Tm S) : Nat → Tm S
  | 0 => a
  | i+1 => σ i

def Params.extend (w : Params P) (n : NF A) (x : R P w.ctx A (sort s)) (f : NF a)
    (y : R P [] a T) (c : Conv T (A.sub w.sub)) : Params P where
  ctx := A :: w.ctx
  sub := add a w.sub
  tel := .cons w.tel n x
  args := by
    refine ⟨w.args.valid, ?_, ?_⟩
    · rintro (_ | i) h
      · exact f
      · exact w.args.nf _ (Nat.lt_of_succ_lt_succ h)
    · intro i U l
      cases l with
      | zero => rw [sub_ren]; exact ⟨_, y, c⟩
      | succ g => rw [sub_ren]; exact w.args.get g

theorem Params.later (w : Params P) (n : NF A) (x : R P w.ctx A (sort s)) (f : NF a)
    (y : R P [] a T) (c : Conv T (A.sub w.sub)) :
    Later w (w.extend n x f y c) Nat.succ :=
  ⟨fun h => .wk h x, fun _ => rfl⟩

def raised : List (Tm S) → (Nat → Nat) → Nat → Nat
  | [], ρ => ρ
  | _ :: Δ, ρ => under (raised Δ ρ)

def lifted : List (Tm S) → (Nat → Tm S) → Nat → Tm S
  | [], σ => σ
  | _ :: Δ, σ => lift (lifted Δ σ)

def move : List (Tm S) → (Nat → Nat) → List (Tm S)
  | [], _ => []
  | A :: Δ, ρ => A.ren (raised Δ ρ) :: move Δ ρ

theorem raisedId (Δ : List (Tm S)) : raised Δ id = id := by
  induction Δ with
  | nil => rfl
  | cons _ _ i => rw [raised, i]; funext j; cases j <;> rfl

theorem moveId (Δ : List (Tm S)) : move Δ id = Δ := by
  induction Δ with
  | nil => rfl
  | cons _ _ i => rw [move, i, raisedId, Spines.renId]

theorem raisedMove (Δ : List (Tm S)) (ρ ψ : Nat → Nat) :
    raised (move Δ ρ) ψ = raised Δ ψ := by
  induction Δ with
  | nil => rfl
  | cons _ _ i => rw [move, raised, raised, i]

theorem liftedMove (Δ : List (Tm S)) (ρ : Nat → Nat) (σ : Nat → Tm S) :
    lifted (move Δ ρ) σ = lifted Δ σ := by
  induction Δ with
  | nil => rfl
  | cons _ _ i => rw [move, lifted, lifted, i]

theorem raisedComp (Δ : List (Tm S)) (ρ ψ : Nat → Nat) :
    (fun i => raised Δ ψ (raised Δ ρ i)) = raised Δ (ψ ∘ ρ) := by
  induction Δ with
  | nil => rfl
  | cons _ _ h =>
    funext i
    cases i with
    | zero => rfl
    | succ j => exact congrArg Nat.succ (congrFun h j)

theorem moveComp (Δ : List (Tm S)) (ρ ψ : Nat → Nat) :
    move (move Δ ρ) ψ = move Δ (ψ ∘ ρ) := by
  induction Δ with
  | nil => rfl
  | cons _ _ i => rw [move, move, move, i, raisedMove, ren_ren, raisedComp]

theorem Later.spec (h : Later w v ρ) (Δ : List (Tm S)) (m : Tm S) :
    (m.ren (raised Δ ρ)).sub (lifted (move Δ ρ) v.sub) = m.sub (lifted Δ w.sub) := by
  rw [sub_ren, liftedMove]
  apply congrArg (fun g => m.sub g)
  funext i
  induction Δ generalizing i with
  | nil => exact h.keep i
  | cons _ _ ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg (fun t : Tm S => sh t) (ih i)

/-- Δ is the list of normal representatives of local declarations Γ.
    Each declaration is specialized with older locals still free. -/
inductive Locals (w : Params P) : List (Tm S) → List (Tm S) → Prop where
  | nil : Locals w [] []
  | cons {Γ Δ : List (Tm S)} {A X : Tm S} {s : S} :
      Locals w Γ Δ → NF X → R P (Δ ++ w.ctx) X (sort s) →
      Red (X.sub (lifted Δ w.sub)) A → Locals w (A :: Γ) (X :: Δ)

theorem Locals.tel (d : Locals w Γ Δ) : Tel P (Δ ++ w.ctx) := by
  induction d with
  | nil => exact w.tel
  | cons _ n x _ i => exact .cons i n x

theorem Locals.shift (d : Locals w Γ Δ) (h : Later w v ρ) (x : R P (Δ ++ w.ctx) m T) :
    R P (move Δ ρ ++ v.ctx) (m.ren (raised Δ ρ)) (T.ren (raised Δ ρ)) := by
  induction d generalizing m T with
  | nil => exact h.wk x
  | @cons Γ Δ A X s d _ y _ i =>
    let θ := fun i => var (S := S) (raised Δ ρ i)
    have k : MapTo P .only (Δ ++ w.ctx) (move Δ ρ ++ v.ctx) θ := by
      refine ⟨valid (i y), ?_⟩
      intro j U l
      unfold θ
      rw [← ren_as_sub]
      exact i (d.tel.valid.vars l)
    have z : R P (move Δ ρ ++ v.ctx) (X.sub θ) (sort s) := by
      unfold θ
      rw [← ren_as_sub]
      exact i y
    have out := transport x (Regular.extend k z)
    have eq : lift θ = fun j => var (under (raised Δ ρ) j) := by funext j; cases j <;> rfl
    rw [eq, ← ren_as_sub, ← ren_as_sub, ← ren_as_sub] at out
    exact out

theorem Locals.moveTo (d : Locals w Γ Δ) (h : Later w v ρ) :
    Locals v Γ (move Δ ρ) := by
  induction d with
  | nil => exact .nil
  | cons d n y r i =>
    refine .cons i (n.ren _) (d.shift h y) ?_
    rw [h.spec]
    exact r

end FrontierResearch.NormalTelescope
