import FrontierResearch.IdentityMap

namespace FrontierResearch.IdentityMap
open Tm Regular ContextStep SortWitness
open SortedBody (SortedAt probe)
open NormalIdentity (checker)
open HeadCall (CanType)
open SortArgument (five)
universe u
variable {S : Type u} {P : Spec S} {e : S} {Γ : List (Tm S)}
  {V W I T : Tm S}

theorem acts (e : S) (V : Tm S) :
    (sh (abstracted V)).sub (specialize e) = sh (image e V) := by
  unfold specialize sh
  rw [sub_ren_succ]
  change sh (app (H e) ((V.ren Nat.succ).inst (H e))) = _
  rw [inst_ren_succ]
  rfl

theorem formed (ax : P.ax e e) (rule : P.rule e e e) (v : R P Γ V (sort e)) :
    R P (F e :: Γ) (abstracted V) (sort e) ∧ R P Γ (image e V) (sort e) := by
  have s := (valid v).sorts ax
  have p := Has.prod s (.wk s s) rule
  exact ⟨.app (B := sort e) (.start p) (.wk v p),
    .app (B := sort e) (.abs (.start s) p) v⟩

theorem exactMap (ax : P.ax e e) (rule : P.rule e e e) (w : R P Γ W (sort e)) :
    MapTo P .only (abstracted W :: F e :: Γ) (image e W :: Γ) (specialize e) := by
  have s := (valid w).sorts ax
  have f : R P Γ (H e) (F e) := .abs (.start s) (.prod s (.wk s s) rule)
  have z : MapTo P .only (F e :: Γ) Γ (single (H e)) := by
    refine ⟨valid f,?_⟩
    intro i A l
    cases l with
    | zero => exact f
    | succ k => rw [← Tm.inst,inst_ren_succ]; exact (valid f).vars k
  have m := transport (formed ax rule w).1 z
  have n := extend z m
  have u : (abstracted W).sub (single (H e)) = image e W := by
    change app (H e) ((W.ren Nat.succ).inst (H e)) = _
    rw [inst_ren_succ]
    rfl
  rw [u] at n
  exact n

theorem unavailable (n : NoPi I) : ¬ R P (I :: Γ) (five e) T := by
  intro d
  obtain ⟨_,_,_,m,_⟩ := Repair.generation d
  obtain ⟨_,_,f,_,_⟩ := Pair.appInv m
  have l := (Pair.varInv f (.succ .zero)).ren Nat.pred
  rw [Thin.lower] at l
  have z := l.ren Nat.pred
  rw [Thin.lower] at z
  exact n z

private theorem leaf {σ : Nat → Tm S} (h : ∀ i, σ i ≠ sort e)
    (p : V.sub σ = sort e) : V = sort e := by
  cases V with
  | var i => exact (h i p).elim
  | sort => exact p
  | _ => cases p

private theorem inner (p : V.sub (lift (lift (specialize e))) = app (var 1) (sort e)) :
    V = app (var 1) (sort e) := by
  cases V with
  | var i =>
    rcases i with _|_|_|_|i <;> cases p
  | app f a =>
    have z := Tm.app.inj p
    have q := z.1
    have t := leaf (by rintro (_|_|_|_|i) <;> intro h <;> cases h) z.2
    cases t
    cases f with
    | var i => rcases i with _|_|_|_|i <;> first | rfl | cases q
    | _ => cases q
  | _ => cases p

/-- No other source body can specialize literally to λd:e.x e.
    This says nothing about reducts of specialized bodies. -/
theorem preimage (p : V.sub (lift (specialize e)) = five e) : V = five e := by
  cases V with
  | var i => rcases i with _|_|_|i <;> cases p
  | lam A b =>
    have z := Tm.lam.inj p
    have t := leaf (by rintro (_|_|_|i) <;> intro h <;> cases h) z.1
    cases t
    cases inner z.2
    rfl
  | _ => cases p

theorem newBody (n : NoPi I) (d : R P (I :: Γ) V T) :
    V.sub (lift (specialize e)) ≠ five e := by
  intro p
  cases preimage p
  exact unavailable n d

/-- Keep V and W convertible, with no assumption of directed reduction. -/
theorem source (ax : P.ax e e) (rule : P.rule e e e)
    (v : R P Γ V (sort e)) (w : R P Γ W (sort e)) (c : Conv V W) :
    let Δ := abstracted W :: F e :: Γ
    let I := sh (abstracted V)
    R P Δ I (sort e) ∧ NoPi I ∧ R P (checker e I :: Δ) (probe e (var 0)) (sort e) := by
  have x := (formed ax rule v).1
  have y := (formed ax rule w).1
  have l : Conv (sh (abstracted V)) (sh (abstracted W)) := by
    obtain ⟨_,r,t⟩ := c.join
    exact .trans (.red ((Red.app (.refl (t := var 0)) (r.ren Nat.succ)).ren Nat.succ))
      (.symm (.red ((Red.app .refl (t.ren Nat.succ)).ren Nat.succ)))
  have n : NoPi (sh (abstracted V)) := by
    intro A B h
    obtain ⟨_,eq,_⟩ := ContextForce.spine (i := 1) (a := sh (sh V)) h
    cases eq
  have z : SortedAt P (abstracted W :: F e :: Γ) (sh (abstracted V)) (var 0) :=
    ⟨_,_,.start y,.wk y y,l⟩
  exact ⟨.wk x y,n,SortedBody.test ax rule (.wk x y) n (a := var 0)
    (fun {_ _ _ _} => SortedBody.replay z)⟩

end FrontierResearch.IdentityMap
