import FrontierResearch.ResultTail
import FrontierResearch.Barrier

namespace FrontierResearch.BareResult
open Tm Regular Uniqueness SortWitness
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {m T U A E X Y a : Tm S} {s : S}

/-- No abstractions anywhere, including in annotations. Free variables
    and unreduced applications headed by a variable are both allowed. -/
inductive Bare : Tm S → Prop
  | var {i : Nat} : Bare (Tm.var i)
  | sort {p : S} : Bare (Tm.sort p)
  | prod {A E : Tm S} : Bare A → Bare E → Bare (pi A E)
  | app {f a : Tm S} : Bare f → Bare a → Bare (Tm.app f a)

theorem Bare.rename (h : Bare T) (ρ : Nat → Nat) : Bare (T.ren ρ) := by
  induction h generalizing ρ with
  | var => exact .var
  | sort => exact .sort
  | prod _ _ i j => exact .prod (i _) (j _)
  | app _ _ i j => exact .app (i _) (j _)

theorem Bare.fixed (h : Bare T) (r : Red T U) : U = T := by
  induction h generalizing U with
  | @var i => exact r.preserve (Q := fun z => z = Tm.var i) (by rintro _ _ rfl p; cases p; rfl) rfl
  | sort => exact r.fromSort
  | prod _ _ i j =>
    obtain ⟨_, _, rfl, b, c⟩ := r.pi_inv
    rw [i b, j c]
  | app f _ i j =>
    obtain ⟨_, _, b, c, rfl | ⟨_, _, rfl, _⟩⟩ := Root.fromApp r
    · rw [i b, j c]
    · cases i b
      cases f

theorem Bare.down (h : Bare T) (c : Conv U T) : Red U T := by
  obtain ⟨_, r, k⟩ := c.join
  rwa [h.fixed k] at r

private theorem move (d : Repair.Infer P Γ m T) (c : Conv T U) :
    Repair.Infer P Γ m U := by
  obtain ⟨_, r, h⟩ := d
  obtain ⟨_, u, l⟩ := (c.symm.trans (.red r)).join
  exact ⟨_, u, .reduce rfl h l⟩

/-- The only missing case of ordinary inference is abstraction.
    Work by syntax to allow an arbitrary R-valid context. -/
theorem Bare.infer (h : Bare m) (v : Valid P .only Γ) (d : D P Γ m T) :
    Repair.Infer P Γ m T := by
  induction h generalizing Γ T with
  | var =>
    cases view d with
    | varAt l c => exact move ⟨_, .refl, v.vars l⟩ c
  | sort =>
    cases view d with
    | ax a c => exact move ⟨_, .refl, v.sorts a⟩ c
  | prod _ _ i j =>
    cases view d with
    | prod a b r c =>
      have x := Repair.exactSort (i v a)
      have y := Repair.exactSort (j (v.extend x) b)
      exact move ⟨_, .refl, .prod x y r⟩ c
  | @app f a _ _ i j =>
    cases view d with
    | app df da c =>
      obtain ⟨_, u, g⟩ := i v df
      obtain ⟨_, _, rfl, p, q⟩ := u.pi_inv
      obtain ⟨_, t, b⟩ := j v da
      obtain ⟨_, l, r⟩ := ((Conv.red p).symm.trans (.red t)).join
      exact move ⟨_, q.sub (single a),
        .app (.reduce rfl g (.pi l .refl)) (.reduce rfl b r)⟩ c

theorem Bare.restore (h : Bare m) (v : Valid P .only Γ) (d : D P Γ m (Tm.sort s)) :
    R P Γ m (Tm.sort s) := Repair.exactSort (h.infer v d)

/-- Only the first n declarations of the source may be replaced by
    terms. Images of the older variables lie beyond the first k targets. -/
def Keeps (n k : Nat) (σ : Nat → Tm S) :=
  ∀ i, n ≤ i → ∃ j, k ≤ j ∧ σ i = var j

variable {n k : Nat} {σ : Nat → Tm S}

theorem Keeps.lifted (e : Keeps n k σ) : Keeps (n+1) (k+1) (lift σ) := by
  rintro (_ | i) p
  · cases p
  obtain ⟨j, q, r⟩ := e i (Nat.le_of_succ_le_succ p)
  exact ⟨j+1, Nat.succ_le_succ q, by rw [lift, r]; rfl⟩

theorem Keeps.plug (n : Nat) (a : Tm S) : Keeps (n+1) n (single a) := by
  rintro (_ | i) p
  · cases p
  exact ⟨i, Nat.le_of_succ_le_succ p, rfl⟩

/-- Follow an arbitrary finite list of ordinary arguments. The same
    context suffices because the initial map already ranges over all targets. -/
inductive ListAt (P : Spec S) (Γ : List (Tm S)) : Tm S → Tm S → Prop
  | nil {T U : Tm S} : Conv T U → ListAt P Γ T U
  | arg {T U A E a : Tm S} : Conv T (pi A E) → D P Γ a A →
      ListAt P Γ (E.inst a) U → ListAt P Γ T U

theorem ListAt.change (p : ListAt P Γ T U) (c : Conv X T) : ListAt P Γ X U := by
  cases p with
  | nil d => exact .nil (c.trans d)
  | arg d g w => exact .arg (c.trans d) g w

/-- No binder in the surrounding context is arbitrary initially. Each
    new abstraction gives one more argument to be supplied later. -/
def Stable (P : Spec S) (n : Nat) (Γ : List (Tm S)) (T : Tm S) :=
  ∀ ⦃Δ σ⦄, MapTo P .ordinary Γ Δ σ → Keeps n 0 σ →
    ∀ ⦃U⦄, ListAt P Δ (T.sub σ) U → ∃ V, Red U V ∧ Bare V

theorem Stable.change (h : Stable P n Γ T) (c : Conv T U) : Stable P n Γ U :=
  fun _ σ w k _ p => h w k (p.change (convSub c σ))

theorem Stable.move (h : Stable P n Γ T) (e : MapTo P .ordinary Γ Δ σ)
    (v : Keeps n k σ) : Stable P k Δ (T.sub σ) := by
  intro Ξ τ f u
  rw [sub_sub]
  have c : MapTo P .ordinary Γ Ξ (fun i => (σ i).sub τ) := by
    refine ⟨f.valid, ?_⟩
    intro i L l
    rw [← sub_sub]
    exact transport (e.vars l) f
  apply h c
  intro i p
  obtain ⟨j, q, r⟩ := v i p
  simp only [r, sub]
  exact u j q

theorem Stable.here (h : Stable P n Γ T) (v : Valid P .ordinary Γ) :
    ∃ Y, Red T Y ∧ Bare Y := by
  have w : MapTo P .ordinary Γ Γ var :=
    ⟨v, fun a => by rw [sub_id]; exact v.vars a⟩
  exact h w (fun i _ => ⟨i,Nat.zero_le _,rfl⟩) (.nil (.red (by rw [sub_id]; exact .refl)))

theorem Stable.apply (h : Stable P n Γ (pi A E)) (d : D P Γ a A) :
    Stable P n Γ (E.inst a) := by
  intro Δ σ w k U q
  rw [sub_inst] at q
  exact h w k (.arg (.red .refl) (transport d w) q)

end FrontierResearch.BareResult
