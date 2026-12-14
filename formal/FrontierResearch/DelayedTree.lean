import FrontierResearch.PrefixBounds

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

theorem enterInst (m a : Tm S) (σ : Nat → Tm S) :
    m.sub (enter σ a) = (m.inst a).sub σ := by
  rw [inst, sub_sub]
  apply congrArg (fun f => m.sub f)
  funext i; cases i <;> rfl

variable {d₀ d₁ : Option Nat}

/-- The test for a tree is made *after* applying σ. A selected call
    checks its body after recording the argument as an unavailable image. -/
inductive Scoped : Option Nat → (Nat → Tm S) → (Nat → Prop) → Tm S → Tm S → Prop
  | keep {d₀ : Option Nat} {σ : _} {K : Nat → Prop} {i : _} :
      K i → Scoped d₀ σ K (var i) (σ i)
  | sort {d₀ : Option Nat} {σ : _} {K : Nat → Prop} {s : _} :
      Scoped d₀ σ K (sort s) (sort s)
  | app {d₀ : Option Nat} {σ : _} {K : Nat → Prop} {f g a b : _} :
      Scoped d₀ σ K f g → Scoped d₀ σ K a b → Scoped d₀ σ K (app f a) (app g b)
  | lam {d₀ : Option Nat} {σ : _} {K : Nat → Prop} {A X b c : _} :
      Scoped d₀ σ K A X → Scoped (deeper d₀) (lift σ) (more K) b c →
      Scoped d₀ σ K (lam A b) (lam X c)
  | pi {d₀ : Option Nat} {σ : _} {K : Nat → Prop} {A X B Y : _} :
      Scoped d₀ σ K A X → Scoped (deeper d₀) (lift σ) (more K) B Y →
      Scoped d₀ σ K (pi A B) (pi X Y)
  | atVar {d₀ : Option Nat} {σ : _} {K : Nat → Prop} {i T : _} :
      Red (σ i) T → Tree T → Scoped d₀ σ K (var i) T
  | atApp {d₀ : Option Nat} {σ : _} {K : Nat → Prop} {f a T : _} :
      Red ((app f a).sub σ) T → Tree T → Scoped d₀ σ K (app f a) T
  /-- Ordinary-only argument. No occurrence can pass through keep. -/
  | call {d₀ : Option Nat} {σ : _} {K : Nat → Prop} {A b a n : _} :
      Scoped d₀ (enter σ a) (skip K) b n → Scoped d₀ σ K (app (lam A b) a) n
  /-- The argument has its own transformation and may be used freely. -/
  | useArg {d₀ : Option Nat} {σ : _} {K : Nat → Prop} {A T a v b n : _} :
      Scoped d₀ σ K A T → Stable d₀ T → Scoped d₀ σ K a v → Scoped d₀ (push σ v) (more K) b n →
      Scoped d₀ σ K (app (lam A b) a) n

theorem Scoped.red (c : Scoped d₀ σ K m n) : Red (m.sub σ) n := by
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

theorem Scoped.tree (r : Red (m.sub σ) n) (t : Tree n) : Scoped d₀ σ K m n := by
  induction m generalizing d₀ σ K n with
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

theorem Scoped.ren (c : Scoped d₀ σ K m n) (e : ∀ i, τ (ρ i) = (σ i).ren κ)
    (g : ∀ i, K i → L (ρ i)) (z : Admits d₀ d₁ (fun i => var (S := S) (κ i))) :
    Scoped d₁ τ L (m.ren ρ) (n.ren κ) := by
  have step {K L : Nat → Prop} {ρ} (g : ∀ i, K i → L (ρ i)) :
      ∀ i, more K i → more L (under ρ i) := by
    rintro (_|i) k
    · trivial
    exact g i k
  have hit {d₁ : Option Nat} {m n : Tm S} {σ τ : Nat → Tm S} {ρ κ : Nat → Nat} {L : Nat → Prop}
      (r : Red (m.sub σ) n) (t : Tree n) (e : ∀ i, τ (ρ i) = (σ i).ren κ) :
      Scoped d₁ τ L (m.ren ρ) (n.ren κ) := by
    apply tree _ (by rw [t.fixed]; exact t)
    rw [sub_ren, funext e, ← ren_sub]
    exact r.ren κ
  induction c generalizing d₁ ρ κ τ L with
  | keep p => rw [← e]; exact .keep (g _ p)
  | sort => exact .sort
  | app _ _ i j => exact .app (i e g z) (j e g z)
  | pi _ _ i j => exact .pi (i e g z) (j (shift e) (step g) z.under)
  | lam _ _ i j => exact .lam (i e g z) (j (shift e) (step g) z.under)
  | atVar r t => exact hit r t e
  | atApp r t => exact hit r t e
  | @call d₀ σ K A b a n _ i =>
    apply Scoped.call
    apply i (ρ := under ρ) _ _ z
    · rintro (_|j)
      · change (a.ren ρ).sub τ = (a.sub σ).ren κ
        rw [sub_ren,ren_sub,funext e]
      · exact e _
    · rintro (_|j) p
      · exact p.elim
      · exact g _ p

  | useArg _ t _ _ i j k =>
    apply Scoped.useArg (i e g z) (t.ren z) (j e g z)
    apply k (ρ := under ρ) _ (step g) z
    rintro (_|l)
    · rfl
    · exact e l

theorem Scoped.up (c : Scoped d₀ σ K m n) :
    Scoped (deeper d₀) (lift σ) (more K) (m.ren Nat.succ) (n.ren Nat.succ) :=
  c.ren (fun _ => rfl) (fun _ k => k) (Admits.shift _)

theorem Scoped.pull (c : Scoped d₀ σ K (m.ren ρ) n) :
    Scoped d₀ (fun i => σ (ρ i)) (fun i => K (ρ i)) m n := by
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
    apply Scoped.tree _ t
    rw [← sub_ren,eq]; exact r
  | app _ _ i j =>
    cases m <;> cases eq
    exact .app (i rfl) (j rfl)
  | lam _ _ i j =>
    cases m <;> cases eq
    apply Scoped.lam (i rfl)
    rw [← shiftK, ← shiftS]; exact j rfl
  | pi _ _ i j =>
    cases m <;> cases eq
    apply Scoped.pi (i rfl)
    rw [← shiftK, ← shiftS]; exact j rfl
  | call _ i =>
    cases m with
    | app f a =>
      cases f <;> cases eq
      apply Scoped.call
      rw [← dropK, ← dropS]; exact i rfl
    | _ => cases eq

  | useArg _ t _ _ i j k =>
    cases m with
    | app f a =>
      cases f <;> cases eq
      apply Scoped.useArg (i rfl) t (j rfl)
      rw [← shiftK, ← pushS]; exact k rfl
    | _ => cases eq

/-- The original C074 relation is the level with unrestricted output substitutions. -/
abbrev Fits (σ : Nat → Tm S) (K : Nat → Prop) (m n : Tm S) := Scoped none σ K m n

theorem Fits.red (c : Fits σ K m n) : Red (m.sub σ) n := Scoped.red c

theorem Fits.tree (r : Red (m.sub σ) n) (t : Tree n) : Fits σ K m n := Scoped.tree r t

theorem Fits.ren (c : Fits σ K m n) (e : ∀ i, τ (ρ i) = (σ i).ren κ)
    (g : ∀ i, K i → L (ρ i)) : Fits τ L (m.ren ρ) (n.ren κ) :=
  Scoped.ren c e g trivial

theorem Fits.up (c : Fits σ K m n) :
    Fits (lift σ) (more K) (m.ren Nat.succ) (n.ren Nat.succ) := Scoped.up c

theorem Fits.pull (c : Fits σ K (m.ren ρ) n) :
    Fits (fun i => σ (ρ i)) (fun i => K (ρ i)) m n := Scoped.pull c

end FrontierResearch.DelayedTree
