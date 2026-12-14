import CaptureAvoid

/-! Replace the marker X by a neutral term F z. If a normal
template could produce the result under F, the input was normal. -/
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

theorem Avoid.lower (h : Avoid (ρ i) (m.ren ρ)) : Avoid i m := by
  induction m generalizing ρ i with
  | var => exact fun e => h (congrArg ρ e)
  | sort => trivial
  | app _ _ l r => exact ⟨l h.1, r h.2⟩
  | lam _ _ l r | pi _ _ l r =>
    exact ⟨l h.1, r (ρ := under ρ) (i := i+1) h.2⟩

theorem raised (k : ¬ Avoid j (σ i)) : ¬ Avoid (j+1) (lift σ (i+1)) :=
  fun x => k (Avoid.lower (ρ := Nat.succ) x)

theorem Avoid.back (k : ¬ Avoid j (σ i)) (x : Avoid j (m.sub σ)) : Avoid i m := by
  induction m generalizing i j σ with
  | var => exact fun e => k (by rw [← e]; exact x)
  | sort => trivial
  | app _ _ a b => exact ⟨a k x.1, b k x.2⟩
  | lam _ _ a b | pi _ _ a b => exact ⟨a k x.1, b (raised k) x.2⟩

theorem original (t : Tagged i m) (k : ¬ Avoid j (σ i)) (n : NF b) (v : Apart j τ)
    (h : m.sub σ = b.sub τ) : NF m ∧ (NonLam b → NonLam m) := by
  induction n generalizing m i j σ τ with
  | @var l =>
    rw [sub] at h
    rcases v l with y | ⟨_, u⟩
    · rw [← h] at y
      have x := hidden t (Avoid.back k y)
      exact ⟨x.1, fun _ => x.2⟩
    · rw [u] at h
      cases t <;> try cases h
      exact ⟨.var, by intro _ _ _ e; cases e⟩
  | sort =>
    cases t with
    | sort => exact ⟨.sort, by intro _ _ _ e; cases e⟩
    | var => exact ⟨.var, by intro _ _ _ e; cases e⟩
    | _ => cases h
  | app _ _ q l r =>
    cases t with
    | app f a =>
      obtain ⟨g, d⟩ := Tm.app.inj h
      exact ⟨.app (l f k v g).1 (r a k v d).1 ((l f k v g).2 q), by intro _ _ _ e; cases e⟩
    | var => exact ⟨.var, by intro _ _ _ e; cases e⟩
    | _ => cases h
  | pi _ _ l r =>
    cases t with
    | pi x y =>
      obtain ⟨g, d⟩ := Tm.pi.inj h
      exact ⟨.pi (l x k v g).1 (r y (raised k) v.up d).1, by intro _ _ _ e; cases e⟩
    | var => exact ⟨.var, by intro _ _ _ e; cases e⟩
    | _ => cases h
  | lam _ _ l r =>
    cases t with
    | lam _ x y =>
      obtain ⟨g, d⟩ := Tm.lam.inj h
      exact ⟨.lam (l x k v g).1 (r y (raised k) v.up d).1, fun u => False.elim (u rfl)⟩
    | var => exact ⟨.var, by intro _ _ _ e; cases e⟩
    | _ => cases h

theorem protectedBody (g : Tagged i B) (u : ¬ PrincipalSupply.WN B)
    (k : ¬ Avoid 0 (σ i)) (p : Passive σ) :
    ¬ ∃ V, Red (pi A (B.sub σ)) V ∧ Made V := by
  rintro ⟨_, l, x⟩
  obtain ⟨_, _, rfl, _, w⟩ := l.pi_inv
  obtain ⟨_, q, rfl⟩ := NeutralReflect.pull p w
  obtain ⟨_, _, _, _, n, _, _, h⟩ := x.pi
  exact u ⟨_, q, (original (g.red q) k n (fresh _) h).1⟩

end FrontierResearch.BinderCapture
