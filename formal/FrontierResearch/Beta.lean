import FrontierResearch.Rules
namespace FrontierResearch
open Tm
universe u
variable {S : Type u}

namespace Tm
theorem ren_ren (b : Tm S) (ρ τ : Nat → Nat) :
    (b.ren ρ).ren τ = b.ren (fun i => τ (ρ i)) := by
  have e : ∀ (f g : Nat → Nat), (fun i => under g (under f i)) = under (fun i => g (f i)) := by
    intro f g; funext i; cases i <;> rfl
  induction b generalizing ρ τ <;> simp only [ren, *]

theorem sub_ren (b : Tm S) (ρ : Nat → Nat) (σ : Nat → Tm S) :
    (b.ren ρ).sub σ = b.sub (fun n => σ (ρ n)) := by
  have e : ∀ (f : Nat → Nat) (g : Nat → Tm S),
      (fun i => lift g (under f i)) = lift (fun i => g (f i)) := by
    intro f g; funext i; cases i <;> rfl
  induction b generalizing ρ σ <;> simp only [ren, sub, *]

theorem ren_sub (b : Tm S) (σ : Nat → Tm S) (ρ : Nat → Nat) :
    (b.sub σ).ren ρ = b.sub (fun n => (σ n).ren ρ) := by
  have e : ∀ (f : Nat → Tm S) g,
      (fun i => (lift f i).ren (under g)) = lift (fun i => (f i).ren g) := by
    intro f g; funext i; cases i with
    | zero => rfl
    | succ n => simp only [lift, ren_ren]; rfl
  induction b generalizing ρ σ <;> simp only [ren, sub, *]

theorem sub_ren_succ (b : Tm S) (σ : Nat → Tm S) :
    (b.ren Nat.succ).sub (lift σ) = (b.sub σ).ren Nat.succ := by
  rw [sub_ren, ren_sub]; rfl

theorem sub_sub (b : Tm S) (σ τ : Nat → Tm S) :
    (b.sub σ).sub τ = b.sub (fun i => (σ i).sub τ) := by
  have e : ∀ (f g : Nat → Tm S),
      (fun i => (lift f i).sub (lift g)) = lift (fun i => (f i).sub g) := by
    intro f g; funext i; cases i with
    | zero => rfl
    | succ n => exact sub_ren_succ (f n) g
  induction b generalizing σ τ <;> simp only [sub, *]

theorem sub_id (b : Tm S) : b.sub var = b := by
  have e : lift (var : Nat → Tm S) = var := by funext i; cases i <;> rfl
  induction b <;> simp only [sub, *]

theorem ren_as_sub (b : Tm S) (ρ : Nat → Nat) :
    b.ren ρ = b.sub (fun n => var (ρ n)) := by
  exact (sub_id _).symm.trans (sub_ren b ρ var)

theorem inst_ren_succ (b a : Tm S) : (b.ren Nat.succ).inst a = b := by
  rw [inst, sub_ren]; exact sub_id b

theorem sub_inst (b a : Tm S) (σ : Nat → Tm S) :
    (b.inst a).sub σ = (b.sub (lift σ)).inst (a.sub σ) := by
  rw [inst, inst, sub_sub, sub_sub]
  apply congrArg (fun f => b.sub f)
  funext n; cases n with
  | zero => rfl
  | succ n => exact (inst_ren_succ (σ n) _).symm

theorem ren_inst (b a : Tm S) (ρ : Nat → Nat) :
    (b.inst a).ren ρ = (b.ren (under ρ)).inst (a.ren ρ) := by
  rw [inst, inst, ren_sub, sub_ren]
  apply congrArg (fun f => b.sub f)
  funext n; cases n <;> rfl
end Tm

variable {a b c : Tm S}

theorem Red.ren (h : Red a b) (ρ : Nat → Nat) : Red (a.ren ρ) (b.ren ρ) := by
  induction h generalizing ρ with
  | refl => exact .refl
  | trans _ _ i j => exact .trans (i _) (j _)
  | beta => rw [ren_inst]; exact .beta
  | app _ _ i j => exact .app (i _) (j _)
  | lam _ _ i j => exact .lam (i _) (j _)
  | pi _ _ i j => exact .pi (i _) (j _)

theorem Red.sub (h : Red a b) (σ : Nat → Tm S) : Red (a.sub σ) (b.sub σ) := by
  induction h generalizing σ with
  | refl => exact .refl
  | trans _ _ i j => exact .trans (i _) (j _)
  | beta => rw [sub_inst]; exact .beta
  | app _ _ i j => exact .app (i _) (j _)
  | lam _ _ i j => exact .lam (i _) (j _)
  | pi _ _ i j => exact .pi (i _) (j _)

theorem Red.pi_inv {A B t : Tm S} (h : Red (Tm.pi A B) t) :
    ∃ C D, t = Tm.pi C D ∧ Red A C ∧ Red B D := by
  generalize e : Tm.pi A B = m at h
  induction h generalizing A B with
  | refl => exact ⟨_, _, e.symm, .refl, .refl⟩
  | trans _ _ i j =>
    obtain ⟨_, _, rfl, ac, bd⟩ := i e
    obtain ⟨_, _, rfl, cu, dv⟩ := j rfl
    exact ⟨_, _, rfl, ac.trans cu, bd.trans dv⟩
  | pi r s => cases e; exact ⟨_, _, rfl, r, s⟩
  | _ => cases e


/-- Parallel β, with a congruence option even at a redex. -/
inductive Par : Tm S → Tm S → Prop
  | var {n} : Par (.var n) (.var n)
  | sort {s} : Par (.sort s) (.sort s)
  | app {f g a b} : Par f g → Par a b → Par (.app f a) (.app g b)
  | lam {A C b d} : Par A C → Par b d → Par (.lam A b) (.lam C d)
  | pi {A C B D} : Par A C → Par B D → Par (.pi A B) (.pi C D)
  | beta {A b d a c} : Par b d → Par a c → Par (.app (.lam A b) a) (d.inst c)

theorem Par.id (a : Tm S) : Par a a := by
  induction a with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j

theorem Par.red (h : Par a b) : Red a b := by
  induction h with
  | var | sort => exact .refl
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j
  | beta _ _ i j => exact .trans (.app (.lam .refl i) j) .beta

theorem Par.ren (h : Par a b) (ρ : Nat → Nat) : Par (a.ren ρ) (b.ren ρ) := by
  induction h generalizing ρ with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app (i _) (j _)
  | lam _ _ i j => exact .lam (i _) (j _)
  | pi _ _ i j => exact .pi (i _) (j _)
  | beta _ _ i j => rw [ren_inst]; exact .beta (i _) (j _)

theorem Par.sub (h : Par a b) {σ τ : Nat → Tm S} (r : ∀ n, Par (σ n) (τ n)) :
    Par (a.sub σ) (b.sub τ) := by
  have up : ∀ {σ τ : Nat → Tm S}, (∀ n, Par (σ n) (τ n)) →
      ∀ n, Par (lift σ n) (lift τ n) := by
    intro σ τ g n; cases n with
    | zero => exact .var
    | succ n => exact (g n).ren _
  induction h generalizing σ τ with
  | var => exact r _
  | sort => exact .sort
  | app _ _ i j => exact .app (i r) (j r)
  | lam _ _ i j => exact .lam (i r) (j (up r))
  | pi _ _ i j => exact .pi (i r) (j (up r))
  | beta _ _ i j => rw [sub_inst]; exact .beta (i (up r)) (j r)

theorem Par.inst {d : Tm S} (h : Par a b) (g : Par c d) :
    Par (a.inst c) (b.inst d) := by
  apply h.sub (σ := single c) (τ := single d)
  intro n; cases n with
  | zero => exact g
  | succ => exact .var

def dev : Tm S → Tm S
  | var n => var n
  | sort s => sort s
  | lam A b => lam (dev A) (dev b)
  | pi A B => pi (dev A) (dev B)
  | app (lam _ b) a => (dev b).inst (dev a)
  | app f a => app (dev f) (dev a)

theorem Par.triangle (h : Par a b) : Par b (dev a) := by
  induction h with
  | var => exact .var
  | sort => exact .sort
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j
  | beta _ _ i j => exact i.inst j
  | @app f g a b hf _ i j =>
    cases f with
    | lam A body =>
      cases hf
      change Par _ (Tm.lam _ _) at i
      cases i with
      | lam _ k => exact .beta k j
    | _ => exact .app i j

private inductive Path : Tm S → Tm S → Prop
  | nil {x} : Path x x
  | cons {x y z} : Par x y → Path y z → Path x z

private theorem Path.trans (r : Path a b) (s : Path b c) : Path a c := by
  induction r with
  | nil => exact s
  | cons h _ i => exact .cons h (i s)

private theorem Path.map (p : Path a b) (F : Tm S → Tm S)
    (k : ∀ {x y}, Par x y → Par (F x) (F y)) : Path (F a) (F b) := by
  induction p with
  | nil => exact .nil
  | cons h _ i => exact .cons (k h) i

private theorem path (h : Red a b) : Path a b := by
  induction h with
  | refl => exact .nil
  | trans _ _ i j => exact i.trans j
  | beta => exact .cons (.beta (.id _) (.id _)) .nil
  | @app f g x y _ _ i j =>
    exact (i.map (fun t => app t x) (fun h => .app h (.id _))).trans
      (j.map (app g) (fun h => .app (.id _) h))
  | @lam f g x y _ _ i j =>
    exact (i.map (fun t => lam t x) (fun h => .lam h (.id _))).trans
      (j.map (lam g) (fun h => .lam (.id _) h))
  | @pi f g x y _ _ i j =>
    exact (i.map (fun t => pi t x) (fun h => .pi h (.id _))).trans
      (j.map (pi g) (fun h => .pi (.id _) h))

private theorem strip (p : Path a b) (q : Par a c) : ∃ d, Par b d ∧ Path c d := by
  induction p generalizing c with
  | nil => exact ⟨_, q, .nil⟩
  | cons r _ i =>
    obtain ⟨d, k, l⟩ := i r.triangle
    exact ⟨d, k, .cons q.triangle l⟩

private theorem diamond (p : Path a b) (q : Path a c) : ∃ d, Red b d ∧ Red c d := by
  induction p generalizing c with
  | nil =>
    refine ⟨_, ?_, .refl⟩
    induction q with
    | nil => exact .refl
    | cons h _ i => exact .trans h.red i
  | cons r _ i =>
    obtain ⟨d, k, l⟩ := strip q r
    obtain ⟨e, m, n⟩ := i l
    exact ⟨e, m, k.red.trans n⟩

theorem Conv.join (h : Conv a b) : ∃ c, Red a c ∧ Red b c := by
  induction h with
  | red r => exact ⟨_, r, .refl⟩
  | symm _ i =>
    obtain ⟨d, p, q⟩ := i
    exact ⟨d, q, p⟩
  | trans _ _ i j =>
    obtain ⟨_, l, p⟩ := i
    obtain ⟨_, q, r⟩ := j
    obtain ⟨d, u, v⟩ := diamond (path p) (path q)
    exact ⟨d, l.trans u, r.trans v⟩

theorem Beta.join (h : Conv a b) : ∃ c, Red a c ∧ Red b c := h.join
end FrontierResearch

/-- Eliminate a raw path using stability under one parallel step. -/
theorem FrontierResearch.Red.preserve {S : Type _} {a b : FrontierResearch.Tm S}
    (r : FrontierResearch.Red a b) {Q : FrontierResearch.Tm S → Prop}
    (step : ∀ {x y}, Q x → FrontierResearch.Par x y → Q y) (ha : Q a) : Q b := by
  have p := FrontierResearch.path r
  clear r
  induction p with
  | nil => exact ha
  | cons h _ ih => exact ih (step ha h)
