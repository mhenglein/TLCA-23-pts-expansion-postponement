import FrontierResearch.Budget
import FrontierResearch.Erasure

namespace FrontierResearch.Functions
open Tm Regular Root Parallel
open Delay (advance)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {m f a b c d A B C L X Y Z W T U : Tm S} {s : S}

private def NonLam (a : Tm S) := ∀ L b, a ≠ lam L b

private theorem liftNonLam {σ : Nat → Tm S} (h : ∀ i, NonLam (σ i)) :
    ∀ i, NonLam (lift σ i) := by
  intro n L b e
  cases n with
  | zero => cases e
  | succ i =>
    simp only [lift] at e
    cases k : σ i with
    | lam => exact h i _ _ k
    | _ => rw [k] at e; cases e

/-- The only obstacle to equality in Development.substitutes is the new
    lambda which an image can place in function position. -/
private theorem commutes (m : Tm S) (σ : Nat → Tm S) (h : ∀ i, NonLam (σ i)) :
    dev (m.sub σ) = (dev m).sub (fun i => dev (σ i)) := by
  have up (σ : Nat → Tm S) : lift (fun i => dev (σ i)) = fun i => dev (lift σ i) := by
    funext i
    cases i with
    | zero => rfl
    | succ => exact (Development.renames _ _).symm
  induction m generalizing σ with
  | var | sort => rfl
  | pi _ _ i j | lam _ _ i j =>
    simp only [dev, sub, i σ h, up, j _ (liftNonLam h)]
  | app f a i j =>
    cases f with
    | lam L b =>
      have eq := (Tm.lam.inj (i σ h)).2
      simp only [dev, sub, sub_inst, j σ h, eq]
    | var k =>
      change dev (app (σ k) (a.sub σ)) = app (dev (σ k)) _
      cases e : σ k with
      | lam => exact (h k _ _ e).elim
      | _ => exact congrArg (Tm.app _) (j σ h)
    | _ =>
      have eq := congr (congrArg Tm.app (i σ h)) (j σ h)
      exact eq

theorem commutesAt (b : Tm S) (h : ∀ L c, a ≠ lam L c) :
    dev (b.inst a) = (dev b).inst (dev a) := by
  have eq : single (dev a) = fun i => dev (single a i) := by
    funext i; cases i <;> rfl
  rw [inst, inst, eq]
  apply commutes
  intro i L c e
  cases i with
  | zero => exact h L c e
  | succ => cases e

/-- Search only the first k developments. No test for normalization and
    no excluded middle on whether an arbitrary term reaches a lambda. -/
private theorem decideAt (k : Nat) (b a : Tm S) :
    (∃ L c, Red a (lam L c)) ∨
      advance k (b.inst a) = (advance k b).inst (advance k a) := by
  induction k generalizing b a with
  | zero => exact .inr rfl
  | succ k i =>
    have go (h : NonLam a) : (∃ L c, Red a (lam L c)) ∨
        advance (k+1) (b.inst a) = (advance (k+1) b).inst (advance (k+1) a) := by
      rcases i (dev b) (dev a) with ⟨_, _, r⟩ | eq
      · exact .inl ⟨_, _, (Par.id a).triangle.red.trans r⟩
      · right
        rw [advance, commutesAt b h]
        exact eq
    cases a with
    | lam => exact .inl ⟨_, _, .refl⟩
    | _ => exact go (by intro _ _ e; cases e)

theorem split (r : Red (b.inst a) U) :
    (∃ L c, Red a (lam L c)) ∨
      ∃ y z, Red b y ∧ Red a z ∧ Red U (y.inst z) := by
  obtain ⟨k, p⟩ := count r
  rcases decideAt k b a with e | eq
  · exact .inl e
  · have q := Delay.bound p
    rw [eq] at q
    exact .inr ⟨_, _, Budget.later (Nat.zero_le k) b, Budget.later (Nat.zero_le k) a, q⟩

/-- The restricted hypothesis. Both premises of abstraction are explicit.
    The argument is already at L, so the initial substitution is exact. -/
def Matched (P : Spec S) : Prop :=
  ∀ {Γ L b B X c s U}, R P (L :: Γ) b B → R P Γ (pi L B) (sort s) →
    R P Γ (lam X c) L → Red (b.inst (lam X c)) U →
    Reach P Γ U (B.inst (lam X c))

theorem necessary (ep : EP P) : Matched P := by
  intro Γ L b B X c s U hb _ hd r
  have g := Subject.reduction (Subject.sound (instantiate hb hd)) r
  obtain ⟨_, p, d⟩ := Repair.drop (ep _ _ _ g)
  exact ⟨_, _, .refl, p, d⟩

/-- A second request to the same function hypothesis makes its actual
    annotation accept d. The new binder reduces from both L and W. -/
theorem matchBinder (gf : Handles P Γ f (pi A B)) (rf : Red f (lam L b))
    (hd : R P Γ d W) (aw : Red A W) :
    ∃ K z E C s, Red L K ∧ Red W K ∧ Red b z ∧ Red B C ∧ Red E C ∧ R P (K :: Γ) z E ∧
      R P Γ (pi K E) (sort s) ∧ R P Γ d K := by
  obtain ⟨_, _, p, q, g⟩ := gf rf
  obtain ⟨_, _, rfl, lx, _⟩ := fromLam p
  obtain ⟨_, _, rfl, ax, _⟩ := q.pi_inv
  obtain ⟨_, _, t, _, _⟩ := Repair.generation g
  obtain ⟨_, _, e, xa, _⟩ := t.pi_inv
  cases e
  obtain ⟨Z, rz, wz⟩ := Conv.join (.trans (.symm (.red ax)) (.red aw))
  have path := rf.trans (Red.lam (lx.trans (xa.trans rz)) .refl)
  obtain ⟨_, _, p, q, g⟩ := gf path
  obtain ⟨_, _, rfl, zk, bz⟩ := fromLam p
  obtain ⟨_, _, rfl, _, bc⟩ := q.pi_inv
  obtain ⟨_, _, h, body, prod⟩ := Repair.generation g
  obtain ⟨_, _, e, _, ec⟩ := h.pi_inv
  cases e
  exact ⟨_, _, _, _, _, lx.trans (xa.trans (rz.trans zk)), wz.trans zk, bz, bc, ec,
    body, prod, .reduce rfl hd (wz.trans zk)⟩

private theorem along (r : Red b c) (p : Red a d) : Red (b.inst a) (c.inst d) :=
  .trans (r.sub (single _)) (arg _ p)

/-- Only the branch where the argument has become a lambda needs the
    extra hypothesis. Even there, its type matches the actual binder. -/
theorem combine (h : Matched P) : Combine P := by
  intro Γ f a A B gf ga U r
  obtain ⟨g, c, fg, ac, k⟩ := fromApp r
  rcases k with rfl | ⟨L, y, rfl, yu⟩
  · obtain ⟨_, _, p, q, u⟩ := gf fg
    obtain ⟨_, _, s, t, v⟩ := ga ac
    obtain ⟨_, _, rfl, ax, bc⟩ := q.pi_inv
    obtain ⟨_, l, m⟩ := Conv.join (.trans (.symm (.red ax)) (.red t))
    exact ⟨_, _, .app p s, along bc (ac.trans s),
      .app (.reduce rfl u (.pi l .refl)) (.reduce rfl v m)⟩
  rcases split yu with ⟨X, v, cv⟩ | ⟨b, d, yb, cd, ub⟩
  · obtain ⟨_, _, p, aw, gd⟩ := ga (ac.trans cv)
    obtain ⟨_, _, rfl, _, _⟩ := fromLam p
    obtain ⟨_, _, _, _, _, _, _, yz, bc, ec, gz, gp, d⟩ := matchBinder gf fg gd aw
    have step := along yz (cv.trans p)
    obtain ⟨_, uj, zj⟩ := Conv.join (.trans (.symm (.red yu)) (.red step))
    obtain ⟨_, _, jv, ct, m⟩ := (h gz gp d zj).reduce (ec.sub (single _))
    exact ⟨_, _, uj.trans jv, (along bc (ac.trans (cv.trans p))).trans ct, m⟩
  · obtain ⟨_, _, p, aw, gd⟩ := ga (ac.trans cd)
    obtain ⟨_, _, _, _, _, _, _, bz, bc, ec, gz, _, d⟩ :=
      matchBinder gf (fg.trans (.lam .refl yb)) gd aw
    exact ⟨_, _, ub.trans (along bz p), along bc (ac.trans (cd.trans p)),
      .reduce rfl (instantiate gz d) (ec.sub (single _))⟩

theorem criterion (P : Spec S) : EP P ↔ Matched P :=
  ⟨necessary, fun h => ofCombine (combine h)⟩

/-- The first sort of a product rule and its result sort must be read
    from the same formation proof. R reductions cannot change a sort. -/
private theorem form (h : R P Γ (pi A B) T) :
    ∃ x y z, T = sort z ∧ R P Γ A (sort x) ∧ P.rule x y z := by
  generalize e : pi A B = m at h
  induction h generalizing A B with
  | prod k _ r => cases e; exact ⟨_, _, _, rfl, k, r⟩
  | @wk _ m _ _ _ _ hx i _ =>
    cases m with
    | pi =>
      change pi _ _ = pi _ _ at e
      cases e
      obtain ⟨_, _, _, rfl, k, r⟩ := i rfl
      exact ⟨_, _, _, rfl, .wk k hx, r⟩
    | _ => cases e
  | reduce _ _ r i =>
    obtain ⟨_, _, _, rfl, k, g⟩ := i e
    exact ⟨_, _, _, r.fromSort, k, g⟩
  | conv bad => cases bad
  | _ => cases e

/-- Any such call needs two rules with one result sort used as a domain
    sort. The result type of a lambda remains a product under reduction. -/
theorem overlap (hp : R P Γ (pi L B) (sort s)) (hd : R P Γ (lam X c) L) :
    ∃ x y u t, P.rule x y u ∧ P.rule u t s := by
  obtain ⟨_, _, h, _, _⟩ := Repair.generation hd
  obtain ⟨_, _, rfl, _, _⟩ := h.pi_inv
  obtain ⟨_, _, _, e, d, r⟩ := form hp
  cases e
  obtain ⟨_, _, _, eq, _, q⟩ := form d
  cases eq
  exact ⟨_, _, _, _, q, r⟩

def Disjoint (P : Spec S) : Prop :=
  ∀ {x y u t s}, P.rule x y u → P.rule u t s → False

theorem disjoint (h : Disjoint P) : EP P := by
  apply (criterion P).mpr
  intro Γ L b B X c s U _ hp hd _
  obtain ⟨_, _, _, _, r, q⟩ := overlap hp hd
  exact (h r q).elim

namespace Control
open Erasure.Control (flat o redex)

theorem flatEP : EP flat := by
  apply disjoint
  rintro _ _ _ _ _ ⟨_, _, eq⟩ ⟨h, _⟩
  cases h.symm.trans eq

/-- The system has a conversion that actually needs the final expansion. -/
theorem flatFinal :
    D flat [o] (var 0) redex ∧ Final flat [o] (var 0) redex ∧ ¬ R flat [o] (var 0) redex := by
  have k : R flat [] o o := .ax ⟨rfl, rfl⟩
  have r := Erasure.Control.input
  have g : D flat [o] (var 0) redex :=
    .conv rfl (Subject.sound (.start k)) (Subject.sound (.wk r.1 k)) (.symm (.red r.2))
  refine ⟨g, flatEP _ _ _ g, ?_⟩
  intro h
  have q : ∀ {Γ m T}, R flat Γ m T → Γ = [o] → m = var 0 → T = o := by
    intro Γ m T d
    induction d with
    | start => intro e _; cases e; rfl
    | @wk _ m _ _ _ _ _ _ _ => intro _ e; cases m <;> cases e
    | reduce _ _ t i =>
      intro e f
      rw [i e f] at t
      exact t.fromSort
    | conv bad => cases bad
    | _ => intro _ e; cases e
  cases q h rfl rfl

open Delay (star)
def idStar := lam star (var 0)
def body : Tm Unit := app (var 0) star

/-- A genuine higher-order input. The two separate developments miss
    the call created at the head of x ★. -/
theorem exposed :
    R Delay.P [pi star star] body star ∧
    R Delay.P [] (pi (pi star star) star) star ∧ R Delay.P [] idStar (pi star star) ∧
    dev (body.inst idStar) = star ∧ (dev body).inst (dev idStar) ≠ star ∧
    Reach Delay.P [] star (star.inst idStar) := by
  have k : R Delay.P [] star star := .ax trivial
  have p : R Delay.P [] (pi star star) star := .prod k (.wk k k) trivial
  exact ⟨.app (B := star) (.start p) (.wk k p), .prod p (.wk k p) trivial,
    .abs (.start k) p, rfl, (by intro e; cases e), ⟨_, _, .refl, .refl, k⟩⟩

end Control
end FrontierResearch.Functions
