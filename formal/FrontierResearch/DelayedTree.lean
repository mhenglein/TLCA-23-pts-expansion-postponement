import FrontierResearch.ChangeSubst

namespace FrontierResearch.DelayedTree
open Tm TypeChange
universe u
variable {S : Type u} {m n a b A B T U X Y : Tm S} {s : S}
  {σ τ δ ε : Nat → Tm S} {K L : Nat → Prop} {ρ κ : Nat → Nat}

/-- K lists the variables permitted outside a selected subtree. -/
def more (K : Nat → Prop) : Nat → Prop
  | 0 => True
  | i+1 => K i

/-- A skipped binder contributes an ordinary image only. -/
def skip (K : Nat → Prop) : Nat → Prop
  | 0 => False
  | i+1 => K i

def push (σ : Nat → Tm S) (v : Tm S) : Nat → Tm S
  | 0 => v
  | i+1 => σ i

def enter (σ : Nat → Tm S) (a : Tm S) := push σ (a.sub σ)

theorem pushInst (m v : Tm S) (σ : Nat → Tm S) :
    m.sub (push σ v) = (m.sub (lift σ)).inst v := by
  rw [inst, sub_sub]
  apply congrArg (fun f => m.sub f)
  funext i; cases i
  · rfl
  · exact (inst_ren_succ _ _).symm

structure Fixed (T : Tm S) : Prop where
  closed : ∀ σ, T.sub σ = T
  normal : ∀ {U}, Red T U → U = T

theorem Fixed.tree (t : Tree T) : Fixed T := ⟨t.closed,fun r => t.normal r⟩

theorem Fixed.ren (d : Fixed T) (ρ : Nat → Nat) : T.ren ρ = T := by
  rw [ren_as_sub,d.closed]

theorem enterInst (m a : Tm S) (σ : Nat → Tm S) :
    m.sub (enter σ a) = (m.inst a).sub σ := by
  rw [inst, sub_sub]
  apply congrArg (fun f => m.sub f)
  funext i; cases i <;> rfl

/-- The test for a tree is made *after* applying σ. A selected call
    checks its body after recording the argument as an unavailable image. -/
inductive Fits : (Nat → Tm S) → (Nat → Prop) → Tm S → Tm S → Prop
  | keep {σ : _} {K : Nat → Prop} {i : _} : K i → Fits σ K (var i) (σ i)
  | sort {σ : _} {K : Nat → Prop} {s : _} : Fits σ K (sort s) (sort s)
  | app {σ : _} {K : Nat → Prop} {f g a b : _} : Fits σ K f g → Fits σ K a b → Fits σ K (app f a) (app g b)
  | lam {σ : _} {K : Nat → Prop} {A X b c : _} : Fits σ K A X → Fits (lift σ) (more K) b c →
      Fits σ K (lam A b) (lam X c)
  | pi {σ : _} {K : Nat → Prop} {A X B Y : _} : Fits σ K A X → Fits (lift σ) (more K) B Y →
      Fits σ K (pi A B) (pi X Y)
  | atVar {σ : _} {K : Nat → Prop} {i T : _} : Red (σ i) T → Tree T → Fits σ K (var i) T
  | atApp {σ : _} {K : Nat → Prop} {f a T : _} : Red ((app f a).sub σ) T → Tree T → Fits σ K (app f a) T
  /-- Ordinary-only argument. No occurrence can pass through keep. -/
  | call {σ : _} {K : Nat → Prop} {A b a n : _} :
      Fits (enter σ a) (skip K) b n → Fits σ K (app (lam A b) a) n
  /-- The argument has its own transformation and may be used freely. -/
  | useArg {σ : _} {K : Nat → Prop} {A T a v b n : _} :
      Fits σ K A T → Fixed T → Fits σ K a v → Fits (push σ v) (more K) b n →
      Fits σ K (app (lam A b) a) n

theorem Fits.red (c : Fits σ K m n) : Red (m.sub σ) n := by
  induction c with
  | keep | sort => exact .refl
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j
  | atVar r _ | atApp r _ => exact r
  | call _ i =>
    rw [enterInst, sub_inst] at i
    exact .trans .beta i
  | useArg _ _ _ _ _ y z =>
    rw [pushInst] at z
    exact (Red.app .refl y).trans (.trans .beta z)

theorem Fits.tree (r : Red (m.sub σ) n) (t : Tree n) : Fits σ K m n := by
  induction m generalizing σ K n with
  | var => exact .atVar r t
  | sort => cases r.fromSort; exact .sort
  | lam => obtain ⟨_,_,rfl,_⟩ := Root.fromLam r; cases t
  | app => exact .atApp r t
  | pi _ _ i j =>
    obtain ⟨_,_,rfl,x,y⟩ := r.pi_inv
    cases t with | node l k => exact .pi (i x l) (j y k)

private theorem shift (e : ∀ i, τ (ρ i) = (σ i).ren κ) :
    ∀ i, lift τ (under ρ i) = (lift σ i).ren (under κ) := by
  rintro (_|i)
  · rfl
  simp only [lift,under,e,ren_ren]

theorem Fits.ren (c : Fits σ K m n) (e : ∀ i, τ (ρ i) = (σ i).ren κ)
    (g : ∀ i, K i → L (ρ i)) : Fits τ L (m.ren ρ) (n.ren κ) := by
  have step {K L : Nat → Prop} {ρ} (g : ∀ i, K i → L (ρ i)) :
      ∀ i, more K i → more L (under ρ i) := by
    rintro (_|i) k
    · trivial
    exact g i k
  have hit {m n : Tm S} {σ τ : Nat → Tm S} {ρ κ : Nat → Nat} {L : Nat → Prop}
      (r : Red (m.sub σ) n) (t : Tree n) (e : ∀ i, τ (ρ i) = (σ i).ren κ) :
      Fits τ L (m.ren ρ) (n.ren κ) := by
    apply tree _ (by rw [t.fixed]; exact t)
    rw [sub_ren, funext e, ← ren_sub]
    exact r.ren κ
  induction c generalizing ρ κ τ L with
  | keep p => rw [← e]; exact .keep (g _ p)
  | sort => exact .sort
  | app _ _ i j => exact .app (i e g) (j e g)
  | pi _ _ i j => exact .pi (i e g) (j (shift e) (step g))
  | lam _ _ i j => exact .lam (i e g) (j (shift e) (step g))
  | atVar r t => exact hit r t e
  | atApp r t => exact hit r t e
  | @call σ K A b a n _ i =>
    apply Fits.call
    apply i (ρ := under ρ)
    · rintro (_|j)
      · change (a.ren ρ).sub τ = (a.sub σ).ren κ
        rw [sub_ren,ren_sub,funext e]
      · exact e _
    · rintro (_|j) p
      · exact p.elim
      · exact g _ p

  | useArg _ t _ _ i j k =>
    apply Fits.useArg (i e g) (by rw [t.ren]; exact t) (j e g)
    apply k (ρ := under ρ) _ (step g)
    rintro (_|l)
    · rfl
    · exact e l

theorem Fits.up (c : Fits σ K m n) :
    Fits (lift σ) (more K) (m.ren Nat.succ) (n.ren Nat.succ) :=
  c.ren (fun _ => rfl) (fun _ k => k)

theorem Fits.pull (c : Fits σ K (m.ren ρ) n) :
    Fits (fun i => σ (ρ i)) (fun i => K (ρ i)) m n := by
  have shiftK (K : Nat → Prop) (ρ : Nat → Nat) :
      (fun i => more K (under ρ i)) = more (fun i => K (ρ i)) := by
    funext i; cases i <;> rfl
  have shiftS (σ : Nat → Tm S) (ρ : Nat → Nat) :
      (fun i => lift σ (under ρ i)) = lift (fun i => σ (ρ i)) := by
    funext i; cases i <;> rfl
  have dropK (K : Nat → Prop) (ρ : Nat → Nat) :
      (fun i => skip K (under ρ i)) = skip (fun i => K (ρ i)) := by
    funext i; cases i <;> rfl
  have dropS (σ : Nat → Tm S) (ρ : Nat → Nat) (a : Tm S) :
      (fun i => enter σ (a.ren ρ) (under ρ i)) = enter (fun i => σ (ρ i)) a := by
    funext i; cases i
    · exact sub_ren a ρ σ
    · rfl
  have pushS (σ : Nat → Tm S) (ρ : Nat → Nat) (v : Tm S) :
      (fun i => push σ v (under ρ i)) = push (fun i => σ (ρ i)) v := by
    funext i; cases i <;> rfl
  generalize eq : m.ren ρ = y at c
  induction c generalizing m ρ with
  | keep p =>
    cases m <;> cases eq
    exact .keep p
  | atVar r t =>
    cases m <;> cases eq
    exact .atVar r t
  | sort =>
    cases m <;> cases eq
    exact .sort
  | atApp r t =>
    apply Fits.tree _ t
    rw [← sub_ren,eq]; exact r
  | app _ _ i j =>
    cases m <;> cases eq
    exact .app (i rfl) (j rfl)
  | lam _ _ i j =>
    cases m <;> cases eq
    apply Fits.lam (i rfl)
    rw [← shiftK, ← shiftS]; exact j rfl
  | pi _ _ i j =>
    cases m <;> cases eq
    apply Fits.pi (i rfl)
    rw [← shiftK, ← shiftS]; exact j rfl
  | call _ i =>
    cases m with
    | app f a =>
      cases f <;> cases eq
      apply Fits.call
      rw [← dropK, ← dropS]; exact i rfl
    | _ => cases eq

  | useArg _ t _ _ i j k =>
    cases m with
    | app f a =>
      cases f <;> cases eq
      apply Fits.useArg (i rfl) t (j rfl)
      rw [← shiftK, ← pushS]; exact k rfl
    | _ => cases eq

end FrontierResearch.DelayedTree
