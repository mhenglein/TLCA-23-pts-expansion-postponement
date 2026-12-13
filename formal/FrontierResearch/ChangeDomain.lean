import FrontierResearch.ChangeSubst
import FrontierResearch.Probe

namespace FrontierResearch.ChangeDomain
open Tm Regular TypeChange ChangeSubst HeadCall Universal
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {A B X Y T U m n a b v w : Tm S}

def paths (S : Type u) : Probe.Paths S where
  rel := Change
  refl := .same _
  trans := Change.trans
  app := Change.app
  lam := Change.lam
  pi := Change.pi
  sub := fun c σ => c.sub (σ := σ) (τ := σ) (fun _ => .same _)
  red := Change.red
  project := Change.project

theorem products (P : Spec S) : Probe.Products P (paths S) := by
  intro Γ A B C s p c
  exact ⟨_, preserves (.pi (.same _) c) p⟩

/-- No assumption on the direction of conversion between A and X. -/
theorem common (d : R P (A :: Γ) b B) (g : R P Γ a X)
    (c : Change A Y) (l : Red X Y) :
    ∃ U, Change (B.inst a) U ∧ R P Γ (b.inst a) U :=
  plug c d (.reduce rfl g l)

theorem atTree (d : R P (A :: Γ) b B) (g : R P Γ a X)
    (k : Conv A X) (r : Red A Y) (t : Tree Y) :
    ∃ U, Change (B.inst a) U ∧ R P Γ (b.inst a) U := by
  obtain ⟨_, x, y⟩ := Conv.join (k.symm.trans (.red r))
  cases t.normal y
  exact common d g (.tree r t) x

/-- Take any assigned type of the direct call. The new assigned type
    lies below it by a change even after trailing type reductions. -/
theorem call (d : R P Γ (app (lam A b) a) T)
    (matchType : ∀ {L}, Red A L → R P Γ a L → ∃ Y, Change A Y ∧ Red L Y) :
    ∃ U, Change T U ∧ R P Γ (b.inst a) U := by
  obtain ⟨_, _, f, k, tail⟩ := Pair.appInv d
  obtain ⟨_, _, r, g, _⟩ := Repair.generation f
  obtain ⟨_, _, eq, t, y⟩ := r.pi_inv
  cases eq
  obtain ⟨_, c, l⟩ := matchType t k
  obtain ⟨_, e, p⟩ := common g k c l
  obtain ⟨_, z, q⟩ := e.project ((y.sub (single a)).trans tail)
  exact ⟨_, z, .reduce rfl p q⟩

theorem treeCall (d : R P Γ (app (lam A b) a) T) (r : Red A Y) (t : Tree Y) :
    ∃ U, Change T U ∧ R P Γ (b.inst a) U := by
  apply call d
  intro L x _
  obtain ⟨_, p, q⟩ := Conv.join ((Conv.red x).symm.trans (.red r))
  cases t.normal q
  exact ⟨_, .tree r t, p⟩

/-- Both the argument and body may reduce first. Their typings
    need not descend from the original derivations. -/
theorem meet (r : Red b w) (s : Red a v)
    (d : R P (A :: Γ) w T) (g : R P Γ v Y) (c : Change A Y) :
    Recover P Γ (b.inst a) := by
  obtain ⟨_, _, h⟩ := plug c d g
  exact ⟨_, (r.sub (single a)).trans (Root.arg w s), _, h⟩

def Apart (P : Spec S) (Γ : List (Tm S)) (b a : Tm S) :=
  ∀ w v L M E, Red b w → Red a v → R P (L :: Γ) w E → Change L M → ¬ R P Γ v M

/-- Allowing a change between independently chosen declarations gives
    exactly the same obstruction as requiring the same declaration.
    In particular the extra flexibility does not shrink that test. -/
theorem apartIff : Apart P Γ b a ↔
    ∀ w v L E, Red b w → Red a v → R P (L :: Γ) w E → ¬ R P Γ v L := by
  constructor
  · exact fun h w v L E r s d => h w v L L E r s d (.same _)
  · intro h w v L M E r s d c g
    obtain ⟨_, z⟩ := ProductHead.previous d
    obtain ⟨_, _, i⟩ := advance d (.same _) (.cons .same c (preserves c z))
    exact h _ _ _ _ r s i g

/-- A residual obligation in one specification. Require the actual
    call, its generating premises and failure of all separate repairs. -/
def Remaining (P : Spec S) :=
  ∀ {Γ A b a T B X s}, R P Γ (app (lam A b) a) T →
    R P (A :: Γ) b B → R P Γ A (sort s) → R P Γ a X → Red A X →
    (∀ Y, Red A Y → ¬ Tree Y) → Apart P Γ b a → Recover P Γ (b.inst a)

theorem restrict (h : Remaining P) : Test P := by
  intro Γ A b a T d
  obtain ⟨_, _, f, k, _⟩ := Pair.appInv d
  obtain ⟨_, _, r, g, p⟩ := Repair.generation f
  obtain ⟨_, _, eq, t, _⟩ := r.pi_inv
  cases eq
  obtain ⟨_, z⟩ := domain p
  apply Classical.byContradiction
  intro miss
  apply miss
  apply h d g z k t
  · intro Y y u
    obtain ⟨_, _, a⟩ := treeCall d y u
    exact miss ⟨_, .refl, _, a⟩
  · intro w v L M E l q i c j
    exact miss (meet l q i j c)

theorem criterion : (∀ (S : Type u) (P : Spec S), EP P) ↔ Remaining Ω :=
  HeadCall.universal.trans ⟨fun h _ _ _ _ _ _ _ _ d _ _ _ _ _ _ => h d, restrict⟩

end FrontierResearch.ChangeDomain
