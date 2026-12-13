import FrontierResearch.Parallel

namespace FrontierResearch.Residual
open Tm
universe u
variable {S : Type u}

/-- A family of permitted lambda annotations. Arbitrary proof trees may
    still contain redexes outside the family. -/
structure Family (S : Type u) where
  allow : Tm S → Prop
  sub : ∀ {A}, allow A → ∀ σ, allow (A.sub σ)
  down : ∀ {A B}, allow A → Red A B → allow B

inductive Step (D : Family S) : Tm S → Tm S → Prop
  | var {n} : Step D (.var n) (.var n)
  | sort {s} : Step D (.sort s) (.sort s)
  | app {f g a b} : Step D f g → Step D a b → Step D (.app f a) (.app g b)
  | lam {A C b d} : Step D A C → Step D b d → Step D (.lam A b) (.lam C d)
  | pi {A C B F} : Step D A C → Step D B F → Step D (.pi A B) (.pi C F)
  | beta {A b d a c} : D.allow A → Step D b d → Step D a c →
      Step D (.app (.lam A b) a) (d.inst c)

variable {D E : Family S} {a b c d A B L T : Tm S}

theorem Step.id (a : Tm S) : Step D a a := by
  induction a with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j

theorem Step.par (h : Step D a b) : Par a b := by
  induction h with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j
  | beta _ _ _ i j => exact .beta i j

theorem Step.ren (h : Step D a b) (ρ : Nat → Nat) : Step D (a.ren ρ) (b.ren ρ) := by
  induction h generalizing ρ with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app (i _) (j _)
  | lam _ _ i j => exact .lam (i _) (j _)
  | pi _ _ i j => exact .pi (i _) (j _)
  | beta l _ _ i j =>
    rw [ren_inst]
    apply Step.beta _ (i _) (j _)
    rw [ren_as_sub]
    exact D.sub l _

theorem Step.sub (h : Step D a b) {σ τ : Nat → Tm S} (r : ∀ n, Step D (σ n) (τ n)) :
    Step D (a.sub σ) (b.sub τ) := by
  have up : ∀ {σ τ : Nat → Tm S}, (∀ n, Step D (σ n) (τ n)) →
      ∀ n, Step D (lift σ n) (lift τ n) := by
    intro σ τ g n; cases n with
    | zero => exact .var
    | succ n => exact (g n).ren _
  induction h generalizing σ τ with
  | var => exact r _
  | sort => exact .sort
  | app _ _ i j => exact .app (i r) (j r)
  | lam _ _ i j => exact .lam (i r) (j (up r))
  | pi _ _ i j => exact .pi (i r) (j (up r))
  | beta l _ _ i j =>
    rw [sub_inst]
    exact .beta (D.sub l _) (i (up r)) (j r)

theorem Step.inst (h : Step D a b) (p : Step D c d) : Step D (a.inst c) (b.inst d) := by
  apply h.sub (σ := single c) (τ := single d)
  intro n; cases n with
  | zero => exact p
  | succ => exact .var

/-- The side that was restricted stays restricted after projection. -/
theorem diamond (p : Step D a b) (q : Par a c) :
    ∃ d, Step D c d ∧ Red b d := by
  induction p generalizing c with
  | var => cases q; exact ⟨_, .var, .refl⟩
  | sort => cases q; exact ⟨_, .sort, .refl⟩
  | pi _ _ i j =>
    cases q with
    | pi r s =>
      obtain ⟨_, h, u⟩ := i r
      obtain ⟨_, k, v⟩ := j s
      exact ⟨_, .pi h k, .pi u v⟩
  | lam _ _ i j =>
    cases q with
    | lam r s =>
      obtain ⟨_, h, u⟩ := i r
      obtain ⟨_, k, v⟩ := j s
      exact ⟨_, .lam h k, .lam u v⟩
  | app f _ i j =>
    cases q with
    | app r s =>
      obtain ⟨_, h, u⟩ := i r
      obtain ⟨_, k, v⟩ := j s
      exact ⟨_, .app h k, .app u v⟩
    | beta r s =>
      obtain ⟨_, h, u⟩ := i (.lam (.id _) r)
      obtain ⟨_, k, v⟩ := j s
      cases h with
      | lam _ hb => exact ⟨_, hb.inst k, .trans (.app u v) .beta⟩
  | beta l _ _ i j =>
    cases q with
    | beta r s =>
      obtain ⟨_, h, u⟩ := i r
      obtain ⟨_, k, v⟩ := j s
      exact ⟨_, h.inst k, .trans (u.sub (single _)) (Root.arg _ v)⟩
    | app f s =>
      cases f with
      | lam t r =>
        obtain ⟨_, h, u⟩ := i r
        obtain ⟨_, k, v⟩ := j s
        exact ⟨_, .beta (D.down l t.red) h k, .trans (u.sub (single _)) (Root.arg _ v)⟩

theorem Step.project (p : Step D a b) (r : Red a c) :
    ∃ d, Step D c d ∧ Red b d := by
  apply r.preserve (Q := fun t => ∃ z, Step D t z ∧ Red b z) _ ⟨_, p, .refl⟩
  rintro _ _ ⟨_, h, u⟩ q
  obtain ⟨_, k, v⟩ := diamond h q
  exact ⟨_, k, u.trans v⟩


inductive Path (D : Family S) : Tm S → Tm S → Prop
  | refl {x} : Path D x x
  | next {x y z} : Step D x y → Path D y z → Path D x z

theorem Path.red (p : Path D a b) : Red a b := by
  induction p with
  | refl => exact .refl
  | next g _ i => exact g.par.red.trans i

theorem Path.trans (p : Path D a b) (q : Path D b c) : Path D a c := by
  induction p with
  | refl => exact q
  | next g _ i => exact .next g (i q)

theorem Path.project (p : Path D a b) (r : Red a c) :
    ∃ d, Path D c d ∧ Red b d := by
  induction p generalizing c with
  | refl => exact ⟨_, .refl, r⟩
  | next g _ i =>
    obtain ⟨_, k, v⟩ := g.project r
    obtain ⟨_, t, w⟩ := i v
    exact ⟨_, .next k t, w⟩

theorem Path.ren (p : Path D a b) (ρ : Nat → Nat) :
    Path D (a.ren ρ) (b.ren ρ) := by
  induction p with
  | refl => exact .refl
  | next g _ i => exact .next (g.ren _) i

theorem Path.sub (p : Path D a b) (σ : Nat → Tm S) : Path D (a.sub σ) (b.sub σ) := by
  induction p with
  | refl => exact .refl
  | next g _ i => exact .next (g.sub (fun _ => .id _)) i

theorem Path.cod (p : Path D a b) (A : Tm S) : Path D (pi A a) (pi A b) := by
  induction p with
  | refl => exact .refl
  | next g _ i => exact .next (.pi (.id _) g) i

theorem Path.product (p : Path D (pi A B) T) :
    ∃ X Y, T = pi X Y ∧ Path D A X ∧ Path D B Y := by
  generalize e : pi A B = t at p
  induction p generalizing A B with
  | refl => exact ⟨_, _, e.symm, .refl, .refl⟩
  | next g _ i =>
    cases e
    cases g with
    | pi h k =>
      obtain ⟨_, _, eq, u, v⟩ := i rfl
      exact ⟨_, _, eq, .next h u, .next k v⟩

/-- One round with the new permission, followed by any number of old rounds. -/
def Change (D E : Family S) (a b : Tm S) : Prop := ∃ t, Step D a t ∧ Path E t b

theorem Change.red (p : Change D E a b) : Red a b := by
  obtain ⟨_, k, h⟩ := p
  exact k.par.red.trans h.red

theorem Change.project (p : Change D E a b) (r : Red a c) :
    ∃ d, Change D E c d ∧ Red b d := by
  obtain ⟨_, k, h⟩ := p
  obtain ⟨_, u, v⟩ := k.project r
  obtain ⟨_, w, z⟩ := h.project v
  exact ⟨_, ⟨_, u, w⟩, z⟩

theorem Change.product (p : Change D E (pi A B) T) :
    ∃ X Y, T = pi X Y ∧ Change D E A X ∧ Change D E B Y := by
  obtain ⟨_, k, h⟩ := p
  cases k with
  | pi g t =>
    obtain ⟨_, _, eq, u, v⟩ := h.product
    exact ⟨_, _, eq, ⟨_, g, u⟩, ⟨_, t, v⟩⟩

theorem Change.inst (p : Change D E a b) (r : Step D c d) :
    Change D E (a.inst c) (b.inst d) := by
  obtain ⟨_, k, h⟩ := p
  exact ⟨_, k.inst r, h.sub _⟩

theorem Change.after (p : Change D E a b) (r : Path E b c) : Change D E a c := by
  obtain ⟨_, k, h⟩ := p
  exact ⟨_, k, h.trans r⟩

end FrontierResearch.Residual
