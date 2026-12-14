import FrontierResearch.MarkedStopHide

namespace FrontierResearch.MarkedStop
open Tm Regular ContextStep
open Erasing (One)
universe u
variable {S : Type u} {a b m n A B X Y Z T U V : Tm S}
  {σ : Nat → Tm S} {τ : Tm S → Nat → Tm S} {ρ κ : Nat → Nat} {i j : Nat}

/-- A copy may be separated from the original variable. Identifying the
    two positions by ρ undoes separation. The old positions embedded by κ
    are unchanged no matter which reduct of a the new position receives. -/
private structure Split (j : Nat) (a : Tm S) (σ : Nat → Tm S) (ρ κ : Nat → Nat)
    (τ : Tm S → Nat → Tm S) : Prop where
  focus : ∀ i A b, σ i = lam A b → i = j
  back : ∃ ψ : Nat → Nat, ∀ k, σ (ψ k) = var k
  undo : ∀ i, ρ (κ i) = i
  old : ∀ b i, τ b (κ i) = σ i
  hit : ∀ {i m}, Red (σ i) m → ∃ b j, Red a b ∧ ρ j = i ∧ τ b j = m

private theorem Split.up (d : Split j a σ ρ κ τ) :
    Split (j+1) a (lift σ) (under ρ) (under κ) (fun b => lift (τ b)) := by
  constructor
  · rintro (_|i) A b e
    · cases e
    simp only [lift] at e
    cases h : σ i with
    | lam => exact congrArg Nat.succ (d.focus _ _ _ h)
    | _ => rw [h] at e; cases e
  · obtain ⟨ψ,v⟩ := d.back
    refine ⟨under ψ,?_⟩
    rintro (_|i)
    · rfl
    · rw [under,lift,v]; rfl
  · rintro (_|i)
    · rfl
    exact congrArg Nat.succ (d.undo i)
  · rintro b (_|i)
    · rfl
    exact congrArg sh (d.old b i)
  · rintro (_|i) m r
    · cases BareResult.Bare.var.fixed r
      exact ⟨a,0,.refl,rfl,rfl⟩
    change Red (sh (σ i)) m at r
    have p := r.ren Nat.pred
    rw [Thin.lower] at p
    obtain ⟨b,j,t,u,v⟩ := d.hit p
    refine ⟨b,j+1,t,congrArg Nat.succ u,?_⟩
    change sh (τ b j) = m
    rw [v,sh,ren_ren]
    refine Eq.trans ?_ (Spines.renId m)
    apply Thin.through r
    rw [sh,ren_ren,ren_ren]
    rfl

private theorem Split.left (d : Split j a σ ρ κ τ) (m : Tm S) :
    (m.ren κ).ren ρ = m := by
  rw [ren_ren,show (fun i => ρ (κ i)) = id from funext d.undo]
  exact Spines.renId _

private theorem Split.right (d : Split j a σ ρ κ τ) (m b : Tm S) :
    (m.ren κ).sub (τ b) = m.sub σ := by
  rw [sub_ren,funext (d.old b)]

private def Step (j : Nat) (m V : Tm S) := Red m V ∨ Hide j m V

private theorem Step.left (p : Step j m V) : Step j (app m a) (app V a) := by
  rcases p with r|r
  · exact .inl (.app r .refl)
  · exact .inr (.app r (.same _))

private theorem Step.right (p : Step j m V) : Step j (app a m) (app a V) := by
  rcases p with r|r
  · exact .inl (.app .refl r)
  · exact .inr (.app (.same _) r)

private theorem Step.ann (p : Step j m V) : Step j (lam m a) (lam V a) := by
  rcases p with r|r
  · exact .inl (.lam r .refl)
  · exact .inr (.lam r (.same _))

private theorem Step.body (p : Step (j+1) m V) : Step j (lam a m) (lam a V) := by
  rcases p with r|r
  · exact .inl (.lam .refl r)
  · exact .inr (.lam (.same _) r)

private theorem Step.dom (p : Step j m V) : Step j (pi m a) (pi V a) := by
  rcases p with r|r
  · exact .inl (.pi r .refl)
  · exact .inr (.pi r (.same _))

private theorem Step.cod (p : Step (j+1) m V) : Step j (pi a m) (pi a V) := by
  rcases p with r|r
  · exact .inl (.pi .refl r)
  · exact .inr (.pi (.same _) r)

/-- At a redex spanning the hole, lift the whole actual contractum
    back into the generic context. It need not be a generic reduct. -/
private theorem Split.span (d : Split j a σ ρ κ τ) (x U : Tm S) :
    ∃ V, Step j (app (var j) x) V ∧ U = V.sub σ := by
  obtain ⟨ψ,g⟩ := d.back
  exact ⟨U.ren ψ,.inr .hit,by rw [sub_ren,funext g,sub_id]⟩

private theorem split (d : Split j a σ ρ κ τ) (r : One (m.sub σ) U) :
    (∃ V, Step j m V ∧ U = V.sub σ) ∨
    ∃ b Z : Tm S, Red a b ∧ Z.ren ρ = m ∧ U = Z.sub (τ b) := by
  induction m generalizing j σ ρ κ τ U with
  | var i =>
    obtain ⟨_,j,t,p,q⟩ := d.hit (i := i) r.red
    exact .inr ⟨_,var j,t,congrArg var p,q.symm⟩
  | sort => cases r
  | app f x l k =>
    simp only [sub] at r
    generalize eq : f.sub σ = F at r
    cases r with
    | beta =>
      cases f with
      | var i =>
        cases d.focus _ _ _ eq
        exact .inl (d.span _ _)
      | lam =>
        simp only [sub,lam.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        exact .inl ⟨_,.inl .beta,(sub_inst ..).symm⟩
      | _ => cases eq
    | funPos h =>
      subst F
      rcases l d h with ⟨_,p,rfl⟩ | ⟨b,z,t,p,rfl⟩
      · exact .inl ⟨_,p.left,rfl⟩
      · exact .inr ⟨b,app z (x.ren κ),t,by rw [ren,p,d.left],by rw [sub,d.right]⟩
    | arg h =>
      subst F
      rcases k d h with ⟨_,p,rfl⟩ | ⟨b,z,t,p,rfl⟩
      · exact .inl ⟨_,p.right,rfl⟩
      · exact .inr ⟨b,app (f.ren κ) z,t,by rw [ren,p,d.left],by rw [sub,d.right]⟩
  | lam A x l k =>
    simp only [sub] at r
    cases r with
    | ann h =>
      rcases l d h with ⟨_,p,rfl⟩ | ⟨b,z,t,p,rfl⟩
      · exact .inl ⟨_,p.ann,rfl⟩
      · exact .inr ⟨b,lam z (x.ren (under κ)),t,
          by rw [ren,p,d.up.left],by rw [sub,d.up.right]⟩
    | body h =>
      rcases k d.up h with ⟨_,p,rfl⟩ | ⟨b,z,t,p,rfl⟩
      · exact .inl ⟨_,p.body,rfl⟩
      · exact .inr ⟨b,lam (A.ren κ) z,t,by rw [ren,p,d.left],by rw [sub,d.right]⟩
  | pi A x l k =>
    simp only [sub] at r
    cases r with
    | dom h =>
      rcases l d h with ⟨_,p,rfl⟩ | ⟨b,z,t,p,rfl⟩
      · exact .inl ⟨_,p.dom,rfl⟩
      · exact .inr ⟨b,pi z (x.ren (under κ)),t,
          by rw [ren,p,d.up.left],by rw [sub,d.up.right]⟩
    | cod h =>
      rcases k d.up h with ⟨_,p,rfl⟩ | ⟨b,z,t,p,rfl⟩
      · exact .inl ⟨_,p.cod,rfl⟩
      · exact .inr ⟨b,pi (A.ren κ) z,t,by rw [ren,p,d.left],by rw [sub,d.right]⟩

private def two (a b : Tm S) : Nat → Tm S
  | 0 => b
  | 1 => a
  | n+2 => var n

private theorem copies (a : Tm S) :
    Split 0 a (single a) Nat.pred Nat.succ (two a) where
  focus := by rintro (_|i) X y h; rfl; cases h
  back := ⟨Nat.succ,fun _ => rfl⟩
  undo := fun _ => rfl
  old := by rintro _ (_|i) <;> rfl
  hit := by
    rintro (_|i) m r
    · exact ⟨m,0,r,rfl,rfl⟩
    · cases BareResult.Bare.var.fixed r
      exact ⟨a,i+2,.refl,rfl,rfl⟩

open Development Parallel
open Delay (advance)

/-- Distinguishing one copy from all others cannot affect which
    constructor or free head variable survives in this normal form. -/
private theorem select (c : Red (Z.ren Nat.pred) (mark i)) :
    Red Z (mark (i+1)) ∨ Red Z (app (var (i+2)) (var 1)) := by
  obtain ⟨k,p⟩ := count c
  have r := Delay.bound p
  have e (n) (m : Tm S) : advance n (m.ren Nat.pred) = (advance n m).ren Nat.pred := by
    induction n generalizing m with
    | zero => rfl
    | succ n j => rw [advance,renames,j]; rfl
  rw [e] at r
  have h := (BareResult.Bare.app .var .var).fixed r
  have u : Red Z (advance k Z) := Budget.later (Nat.zero_le k) Z
  generalize advance k Z = v at h u
  cases v with
  | app f a =>
    cases f with
    | var j =>
      cases a with
      | var l =>
        cases j with
        | zero => cases h
        | succ j =>
          cases l with
          | zero => cases h; exact .inl u
          | succ l => cases h; exact .inr u
      | _ => cases (Tm.app.inj h).2
    | _ => cases (Tm.app.inj h).1
  | _ => cases h

private theorem keepFirst (t : Red Z (mark (i+1))) (a b : Tm S) :
    ∃ G : Tm S, Red G (mark i) ∧ Z.sub (two a b) = G.inst b := by
  let θ : Nat → Tm S := lift (single a)
  refine ⟨Z.sub θ,t.sub θ,?_⟩
  rw [inst,sub_sub]
  apply congrArg (fun f => Z.sub f)
  funext n
  match n with
  | 0 => rfl
  | 1 => exact (inst_ren_succ a b).symm
  | n+2 => rfl

private theorem keepSecond (t : Red Z (app (var (i+2)) (var 1))) (a b : Tm S) :
    ∃ G : Tm S, Red G (mark i) ∧ Z.sub (two a b) = G.inst a := by
  refine ⟨Z.inst (sh b),t.sub (single (sh b)),?_⟩
  rw [inst,inst,sub_sub]
  apply congrArg (fun f => Z.sub f)
  funext n
  cases n with
  | zero => exact (inst_ren_succ b a).symm
  | succ n => cases n <;> rfl

/-- Project an arbitrary compatible reduction without taking a single
    further step on its target, even if the marked argument was copied. -/
theorem project (h : Red Z (mark i))
    (r : Red (Z.inst a) U) : ∃ b G : Tm S, Red a b ∧ Red G (mark i) ∧ U = G.inst b := by
  refine Erasing.iterate (G := fun m => ∃ b G : Tm S, Red a b ∧ Red G (mark i) ∧ m = G.inst b)
    ?_ r ⟨a,Z,.refl,h,rfl⟩
  rintro _ v step ⟨b,G,l,g,rfl⟩
  have x := copies b
  rcases split (m := G) x step with ⟨m,u,e⟩ | ⟨m,t,f,e,rfl⟩
  · refine ⟨b,m,l,?_,e⟩
    rcases u with u|u
    · exact (BareResult.Bare.app .var .var).down ((Conv.red u).symm.trans (.red g))
    · exact u.erased g
  · rw [← e] at g
    rcases select g with d | d
    · obtain ⟨y,k,q⟩ := keepFirst d b m
      exact ⟨m,y,l.trans f,k,q⟩
    · obtain ⟨y,k,q⟩ := keepSecond d b m
      exact ⟨b,y,l,k,q⟩

/-- Expose the single-step split before selecting which copy survives.
    In the separation case either index can be retained as the hole. -/
theorem separate (s : One (Z.inst a) U) :
    (∃ V, (Red Z V ∨ Hide 0 Z V) ∧ U = V.inst a) ∨
    ∃ b G : Tm S, Red a b ∧ G.ren Nat.pred = Z ∧
      U = (G.sub (lift (single a))).inst b ∧ U = (G.inst (sh b)).inst a := by
  rcases split (m := Z) (copies a) s with p | ⟨b,G,h,k,rfl⟩
  · exact .inl p
  refine .inr ⟨_, _, h, k, ?_, ?_⟩
  · rw [inst, sub_sub]
    apply congrArg (fun f => G.sub f)
    funext n
    match n with
    | 0 => rfl
    | 1 => exact (inst_ren_succ a b).symm
    | n+2 => rfl
  · rw [inst, inst, sub_sub]
    apply congrArg (fun f => G.sub f)
    funext n
    cases n with
    | zero => exact (inst_ren_succ b a).symm
    | succ n => cases n <;> rfl

end FrontierResearch.MarkedStop
