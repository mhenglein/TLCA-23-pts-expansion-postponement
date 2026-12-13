import FrontierResearch.MarkedEP

namespace FrontierResearch.Binary
open Tm Marks Decoration Regular
universe u
variable {S : Type u}

/-- Binary mark typing. The extra raw symbol none occurs only at the
    head of a saturated mark. Cast uses just the common reduct fragment
    of beta-kappa equality. No typing rule for a partial K is needed. -/
inductive HasK (P : Spec S) : List (Raw S) → Raw S → Raw S → Prop
  | ax {s t} : P.ax s t → HasK P [] (sort (some s)) (sort (some t))
  | start {Γ A s} : HasK P Γ A (sort (some s)) → HasK P (A :: Γ) (var 0) (A.ren Nat.succ)
  | wk {Γ m T A s} : HasK P Γ m T → HasK P Γ A (sort (some s)) →
      HasK P (A :: Γ) (m.ren Nat.succ) (T.ren Nat.succ)
  | prod {Γ A B s t u} : HasK P Γ A (sort (some s)) → HasK P (A :: Γ) B (sort (some t)) →
      P.rule s t u → HasK P Γ (pi A B) (sort (some u))
  | abs {Γ A b B s} : HasK P (A :: Γ) b B → HasK P Γ (pi A B) (sort (some s)) →
      HasK P Γ (lam A b) (pi A B)
  | app {Γ f a A B} : HasK P Γ f (pi A B) → HasK P Γ a A → HasK P Γ (app f a) (B.inst a)
  | cast {Γ m A B W s} : HasK P Γ m A → HasK P Γ B (sort (some s)) →
      Steps A W → Steps B W → HasK P Γ m B
  | keep {Γ m A n B} : HasK P Γ m A → HasK P Γ n B → HasK P Γ (keep m n) A

def Normalizes (P : Spec S) : Prop := ∀ {Γ m T}, HasK P Γ m T → SN m

def plain : Tm S → Raw S
  | var i => var i
  | sort s => sort (some s)
  | pi A B => pi (plain A) (plain B)
  | lam A b => lam (plain A) (plain b)
  | app f a => app (plain f) (plain a)

variable {P : Spec S} {Γ : List (Tm S)} {Ξ : List (Raw S)}
  {m n T A B : Tm S} {x y X Y : Raw S} {s : S}

private theorem renames (m : Tm S) (ρ : Nat → Nat) :
    plain (m.ren ρ) = (plain m).ren ρ := by
  induction m generalizing ρ <;> simp only [ren, plain, *]

private theorem substitutes (m : Tm S) (σ : Nat → Tm S) :
    plain (m.sub σ) = (plain m).sub (fun i => plain (σ i)) := by
  have e (σ : Nat → Tm S) :
      (fun i => plain (lift σ i)) = lift (fun i => plain (σ i)) := by
    funext i; cases i with
    | zero => rfl
    | succ => exact renames _ _
  induction m generalizing σ <;> simp only [sub, plain, *]

private theorem instanceEq (b a : Tm S) :
    plain (b.inst a) = (plain b).inst (plain a) := by
  have e : (fun i => plain (single a i)) = single (plain a) := by
    funext i; cases i <;> rfl
  rw [inst, substitutes, e]; rfl

private theorem reduces (r : Red m n) : Steps (plain m) (plain n) := by
  induction r with
  | refl => exact .refl
  | trans _ _ i j => exact .trans i j
  | beta => rw [instanceEq]; exact .cons .beta .refl
  | pi _ _ i j => exact .pi i j
  | lam _ _ i j => exact .lam i j
  | app _ _ i j => exact .app i j

private theorem shift (r : Step x y) (ρ : Nat → Nat) : Step (x.ren ρ) (y.ren ρ) := by
  induction r generalizing ρ with
  | drop => exact .drop
  | beta => rw [ren_inst]; exact .beta
  | fn _ i => exact .fn (i _)
  | arg _ i => exact .arg (i _)
  | dom _ i => exact .dom (i _)
  | cod _ i => exact .cod (i _)
  | ann _ i => exact .ann (i _)
  | body _ i => exact .body (i _)

private theorem shifts (r : Steps x y) (ρ : Nat → Nat) : Steps (x.ren ρ) (y.ren ρ) := by
  induction r with
  | refl => exact .refl
  | cons h _ j => exact .cons (shift h _) j

private theorem maps (x : Raw S) {σ τ : Nat → Raw S} (q : ∀ i, Steps (σ i) (τ i)) :
    Steps (x.sub σ) (x.sub τ) := by
  have up {σ τ : Nat → Raw S} (q : ∀ i, Steps (σ i) (τ i)) :
      ∀ i, Steps (lift σ i) (lift τ i) := by
    intro i; cases i with
    | zero => exact .refl
    | succ => exact shifts (q _) _
  induction x generalizing σ τ with
  | var i => exact q i
  | sort => exact .refl
  | app _ _ i j => exact .app (i q) (j q)
  | lam _ _ i j => exact .lam (i q) (j (up q))
  | pi _ _ i j => exact .pi (i q) (j (up q))

private theorem instRight (B : Raw S) (q : Steps x y) :
    Steps (B.inst x) (B.inst y) := by
  apply maps
  intro i; cases i with
  | zero => exact q
  | succ => exact .refl

theorem project (g : Tag P Γ m T x) : Steps x (plain m) := by
  induction g with
  | atom | srt => exact .refl
  | prod _ _ _ i j => exact .pi i j
  | abs _ _ _ _ i j _ => exact .lam i (.cons .drop j)
  | app _ _ i j => exact .app i j
  | conv _ _ _ i => exact i

private theorem getDomain (h : HasK P Ξ (pi X Y) y) :
    ∃ s, HasK P Ξ X (sort (some s)) := by
  generalize e : pi X Y = x at h
  induction h generalizing X Y with
  | prod a _ _ => cases e; exact ⟨_, a⟩
  | @wk _ m _ _ _ _ hx ih _ =>
    cases m with
    | pi C D =>
      change pi X Y = pi _ _ at e
      cases e
      obtain ⟨s, hs⟩ := ih rfl
      exact ⟨s, .wk hs hx⟩
    | _ => cases e
  | cast _ _ _ _ ih _ => exact ih e
  | _ => cases e

private inductive Link (P : Spec S) : List (Tm S) → List (Raw S) → Prop
  | nil : Link P [] []
  | cons {Γ : List (Tm S)} {Ξ : List (Raw S)} {A : Tm S} {X : Raw S} {s : S} : Link P Γ Ξ → HasK P Ξ (plain A) (sort (some s)) →
      HasK P Ξ X (sort (some s)) → Steps X (plain A) → Link P (A :: Γ) (X :: Ξ)

private theorem castPlain (h : HasK P Ξ x (plain A)) (g : HasK P Ξ (plain B) (sort (some s)))
    (c : Conv A B) : HasK P Ξ x (plain B) := by
  obtain ⟨_, p, q⟩ := c.join
  exact .cast h g (reduces p) (reduces q)

private theorem embed (d : D P Γ m T) (l : Link P Γ Ξ) :
    HasK P Ξ (plain m) (plain T) := by
  induction d generalizing Ξ with
  | ax a => cases l; exact .ax a
  | start =>
    cases l with
    | cons _ a x p =>
      rw [renames]
      exact .cast (.start x) (.wk a x) (shifts p _) .refl
  | wk _ _ i _ =>
    cases l with
    | cons l _ x _ => rw [renames, renames]; exact .wk (i l) x
  | prod _ _ r i j =>
    have a := i l
    exact .prod a (j (.cons l a a .refl)) r
  | abs _ _ i j =>
    have p := j l
    obtain ⟨_, a⟩ := getDomain p
    exact .abs (i (.cons l a a .refl)) p
  | app _ _ i j => rw [instanceEq]; exact .app (i l) (j l)
  | conv _ _ _ c i j => exact castPlain (i l) (j l) c
  | reduce bad => cases bad

private theorem plainContext (d : D P Γ m T) : Link P Γ (Γ.map plain) := by
  induction d with
  | ax => exact .nil
  | start a i | wk _ a _ i => exact .cons i (embed a i) (embed a i) .refl
  | prod _ _ _ i _ | app _ _ i _ | conv _ _ _ _ i _ => exact i
  | abs _ _ _ i => exact i
  | reduce bad => cases bad

private theorem typedIn (h : Tag P Γ m T x) (l : Link P Γ Ξ) :
    HasK P Ξ x (plain T) := by
  induction h generalizing Ξ with
  | atom d | srt d => exact embed d l
  | prod a _ r i j =>
    have k := i l
    exact .prod k (j (.cons l (embed (forget a) l) k (project a))) r
  | @abs Γ A b B L c E s t u a g e r i j k =>
    have w := i l
    have link := Link.cons l (embed (forget a) l) w (project a)
    have intro := HasK.abs (.keep (j link) (k link)) (.prod w (embed (forget e) link) r)
    have target := embed (Has.prod (forget a) (forget e) r) l
    exact .cast intro target (.pi (project a) .refl) .refl
  | @app Γ f a A B g d hf ha i j =>
    rcases regular (forget hf) with ⟨_, e⟩ | ⟨_, p⟩
    · cases e
    obtain ⟨_, hb⟩ := codomain p
    have result := embed (instantiate hb (forget ha)) l
    rw [instanceEq] at result ⊢
    exact .cast (.app (i l) (j l)) result (instRight _ (project ha)) .refl
  | conv _ d c i => exact castPlain (i l) (embed d l) c

/-- The output type and context are plain. Each discarded branch is
    independently typed, including those nested in annotations. -/
theorem typed (h : Tag P Γ m T x) : HasK P (Γ.map plain) x (plain T) :=
  typedIn h (plainContext (forget h))

theorem postponement (sn : Normalizes P) : EP P :=
  MarkedEP.postponement fun h => sn (typed h)

end FrontierResearch.Binary
