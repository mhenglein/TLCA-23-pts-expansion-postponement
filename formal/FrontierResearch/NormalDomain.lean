import FrontierResearch.PairedFit
import FrontierResearch.PairWitness.Principal

namespace FrontierResearch.NormalDomain
open Tm Regular Uniqueness SortPaths SortTransfer PairedSort FamilyRoute BareResult
open PairWitness (up)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B U V N T : Tm S} {s t p q : S} {ρ τ : Nat → Nat}

/-- Extend a context by fresh variables declared at literal sorts.
    The last parameter embeds the old indices. -/
inductive Extra (P : Spec S) (Γ : List (Tm S)) : List (Tm S) → (Nat → Nat) → Prop
  | same : Extra P Γ Γ id
  | add {Δ : List (Tm S)} {ρ : Nat → Nat} {s t : S} : Extra P Γ Δ ρ → P.ax s t →
      Extra P Γ (sort s :: Δ) (fun i => ρ i + 1)

theorem Extra.trans (h : Extra P Γ Δ ρ) (g : Extra P Δ Ξ τ) :
    Extra P Γ Ξ (fun i => τ (ρ i)) := by
  induction g with
  | same => exact h
  | add _ a ih => exact ih.add a

theorem Extra.push (h : Extra P Γ Δ ρ) (a : R P Γ A (sort s)) :
    R P Δ (A.ren ρ) (sort s) := by
  induction h with
  | same => rwa [Spines.renId]
  | add _ x ih =>
    have d := Has.wk ih ((valid ih).sorts x)
    rw [ren_ren] at d
    exact d

/-- Descend through one unused binder, including for a reduct of
    a shifted subject. Its sorting need not have come from below. -/
private theorem drop (v : Valid P .only Γ) (r : Red (up U) T)
    (h : R P (A :: Γ) T (sort q)) :
    ∃ E, Red U E ∧ R P Γ E (sort q) := by
  have l := r.ren Nat.pred
  rw [Thin.lower] at l
  exact ⟨_, l, Thin.drop v h r⟩

theorem Extra.pull (h : Extra P Γ Δ ρ) (v : Valid P .only Γ)
    (r : Red (U.ren ρ) T) (d : R P Δ T (sort q)) :
    ∃ E, Red U E ∧ R P Γ E (sort q) := by
  induction h generalizing T with
  | same => rw [Spines.renId] at r; exact ⟨_,r,d⟩
  | @add Ξ τ s t f a ih =>
    have l : Red (up (U.ren τ)) T := by rwa [up, ren_ren]
    have w := f.push (v.sorts a)
    obtain ⟨_,k,b⟩ := drop (valid w) l d
    exact ih k b

private theorem fresh (h : R P Γ A (sort s)) (a : P.ax s t) (v : Valid P .only Δ) :
    ∃ Ξ ρ N, Extra P Δ Ξ ρ ∧ Bare N ∧ R P Ξ N (sort s) ∧
      ∀ {p}, R P Ξ N (sort p) → R P Γ A (sort p) := by
  refine ⟨_, _, var 0, .add .same a, .var, .start (v.sorts a), ?_⟩
  intro p d
  have eq : Red (sort s) (sort p) := Pair.varInv d .zero
  cases eq.fromSort
  exact h

/-- Construct N in an extension of any given R-valid prefix. Every sort of N
    transfers back to the original A in its old context. Conversion between
    A and N is unnecessary. The induction tracks a path to the requested
    sort because a last rule may reduce the assignment. -/
theorem representative (h : R P Γ A (sort s)) (v : Valid P .only Δ) :
    ∃ Ξ ρ N, Extra P Δ Ξ ρ ∧ Bare N ∧ R P Ξ N (sort s) ∧
      ∀ {p}, R P Ξ N (sort p) → R P Γ A (sort p) := by
  suffices ∀ {Γ A U}, R P Γ A U → ∀ {s Δ}, Red U (sort s) → Valid P .only Δ →
      ∃ Ξ ρ N, Extra P Δ Ξ ρ ∧ Bare N ∧ R P Ξ N (sort s) ∧
        ∀ {p}, R P Ξ N (sort p) → R P Γ A (sort p) from this h .refl v
  intro Γ A U g
  induction g with
  | ax a =>
    intro s Δ r w
    cases r.fromSort
    refine ⟨_, _, _, .same, .sort, w.sorts a, ?_⟩
    intro p d
    cases view (Subject.sound d) with
    | ax b c => cases sortEq c; exact .ax b
  | start a =>
    intro s Δ r w
    have u := Subject.reduction (Subject.sound (.wk a a)) r
    cases view u with
    | ax b _ => exact fresh (.reduce rfl (.start a) r) b w
  | wk _ d ih _ =>
    intro s Δ r w
    have l := r.ren Nat.pred
    rw [Thin.lower] at l
    obtain ⟨_, _, N, x, n, y, back⟩ := ih l w
    exact ⟨_, _, N, x, n, y, fun k => .wk (back k) d⟩
  | prod _ _ rule i j =>
    intro s Δ r w
    cases r.fromSort
    obtain ⟨_, _, M, a, m, x, left⟩ := i .refl w
    obtain ⟨_, τ, N, b, n, y, right⟩ := j .refl (valid x)
    -- M and N use disjoint fresh declarations. The new product is
    -- nondependent. The original codomain may still depend on its binder.
    have z := b.push x
    refine ⟨_, _, pi (M.ren τ) (up N), a.trans b,
      .prod (m.rename τ) (n.rename Nat.succ), .prod z (.wk y z) rule, ?_⟩
    intro p d
    obtain ⟨_, _, l, k, r⟩ := Pair.form d
    obtain ⟨_, g, u⟩ := b.pull (valid x) .refl l
    obtain ⟨_, f, t⟩ := drop (valid z) (U := N) .refl k
    rw [m.fixed g] at u
    rw [n.fixed f] at t
    exact .prod (left u) (right t) r
  | abs b d _ _ =>
    intro s Δ r _
    exact False.elim (noLambda (Subject.sound (.reduce rfl (.abs b d) r)))
  | app f a _ _ =>
    intro s Δ r w
    have d := Has.reduce rfl (Has.app f a) r
    obtain ⟨_, _, _, x, _⟩ := active (Subject.sound d)
    exact fresh d x w
  | conv bad => cases bad
  | reduce _ _ e ih => exact fun r w => ih (e.trans r) w

/-- The two extra rules together with e:u allow a test of the
    codomain sort q for a product of sort t. -/
def Support (P : Spec S) (q t : S) : Prop :=
  ∃ e u v w, P.ax e u ∧ P.rule t u v ∧ P.rule q e w

private def receiver (N B : Tm S) (e : S) :=
  pi (pi N (up B)) (sort e)

/-- Under k and y this is k (λd:N.y). -/
private def tag (N : Tm S) := app (var 1) (lam (up (up N)) (var 1))

private theorem fixed (n : Bare N) (r : Red (tag N) T) : T = tag N := by
  obtain ⟨_, _, f, a, rfl | ⟨_, _, h, _⟩⟩ := Root.fromApp r
  · obtain ⟨_, _, rfl, g, b⟩ := Root.fromLam a
    rw [Bare.var.fixed f, ((n.rename Nat.succ).rename Nat.succ).fixed g, Bare.var.fixed b]
    rfl
  · cases Bare.var.fixed f
    cases h

/-- Obtain the new rule and an actual sorting below U.
    Its first input can be any sort of the normal domain. -/
theorem testRule (test : Pair.Test P) (n : Bare N) (a : R P Γ N (sort s))
    (d : R P Γ V (sort q)) (f : R P Γ U (sort p)) (c : Conv V U)
    (rule : P.rule s q t) (support : Support P q t) :
    ∃ E s' r t', R P Γ N (sort s') ∧ Red U E ∧ R P Γ E (sort r) ∧ P.rule s' r t' := by
  obtain ⟨e, _, v, w, ax, left, right⟩ := support
  have product := Has.prod a (.wk d a) rule
  have k : R P Γ (receiver N V e) (sort v) :=
    .prod product (.wk ((valid a).sorts ax) product) left
  have y := Has.wk d k
  have z := Has.wk (.wk a k) y
  have fn : R P (up V :: receiver N V e :: Γ) (var 1)
      (receiver (up (up N)) (up (up V)) e) := by
    have l := Has.wk (.start k) y
    change R P _ _ (up (up (receiver N V e))) at l
    simp only [receiver, up, ren, ren_ren] at l ⊢
    exact l
  have g : R P (up V :: receiver N V e :: Γ) (tag N) (sort e) :=
    .app (B := sort e) fn (.abs (.wk (.start y) z) (.prod z (.wk (.wk y y) z) rule))
  have h : R P (receiver N V e :: Γ) (pi (up V) (tag N)) (sort w) := .prod y g right
  have l := Has.wk f k
  have init := PairWitness.initial h l .nil (Spines.convRen c Nat.succ)
  obtain ⟨_, _, r, sorted⟩ := (PairWitness.answer h l .nil
    (Spines.convRen c Nat.succ)).mp (test h l init)
  rw [fixed n r] at sorted
  obtain ⟨_, _, _, arg, _⟩ := Pair.appInv sorted
  obtain ⟨_, _, _, body, formed⟩ := Repair.generation arg
  obtain ⟨_, _, dN, dE, newRule⟩ := Pair.form formed
  have base := valid k
  have one := base.extend k
  have two := one.extend l
  have dN' := Thin.drop one dN (m := up N) .refl
  rw [Thin.lower] at dN'
  have dN'' := Thin.drop base dN' (m := N) .refl
  rw [Thin.lower] at dN''
  -- Remove d, the argument variable, then k. The original body binder remains.
  have path : Red (up (up (up U))) _ := Pair.varInv body (.succ .zero)
  obtain ⟨_, r₂, b₂⟩ := drop two path dE
  obtain ⟨_, r₁, b₁⟩ := drop one r₂ b₂
  obtain ⟨_, r₀, b₀⟩ := drop base r₁ b₁
  exact ⟨_, _, _, _, dN'', r₀, b₀, newRule⟩

/-- At each possible obstruction allow either a fallback for p
    or the two rules for the independent test at q. -/
def Condition (P : Spec S) : Prop :=
  ∀ {p q s t i}, Route P (Start P) p q → Path P p q i → ¬ Inert P i →
    P.rule s q t → (∃ c, P.rule s p c) ∨ Support P q t

theorem ofGuard (h : PairedFit.Guard P) : Condition P :=
  fun r k i g => .inl (h r k i g)

theorem ofRules (h : ∀ {s q t}, P.rule s q t → Support P q t) : Condition P :=
  fun _ _ _ g => .inr (h g)

/-- Rebuild a product over the original A. The two sorts used
    in the new formation need not be the original inputs. -/
theorem rebuild (ok : Condition P) (test : Pair.Test P) (a : R P Γ A (sort s))
    (d : R P (A :: Γ) V (sort q)) (f : R P (A :: Γ) U (sort p))
    (c : Conv V U) (rule : P.rule s q t) :
    ∃ E j, Red U E ∧ R P Γ (pi A E) (sort j) := by
  by_cases repaired : Repaired P (A :: Γ) U q
  · obtain ⟨_, k, b⟩ := repaired
    exact ⟨_, _, k, .prod a b rule⟩
  have g := Subject.sound d
  obtain ⟨_, l, r⟩ := c.symm.join
  have route := toRules (trace f l (Subject.reduction g r) (fun y => repaired ⟨_,.refl,y⟩))
  obtain ⟨_, path, bad⟩ := diagonal (valid f) (Subject.sound f) g c.symm repaired
  rcases ok route path bad.activeBelow rule with ⟨_, reuse⟩ | support
  · exact ⟨_, _, .refl, .prod a f reuse⟩
  obtain ⟨_, ρ, _, h, n, b, back⟩ := representative a (valid f)
  obtain ⟨_, _, _, _, x, k, y, newRule⟩ :=
    testRule test n b (h.push d) (h.push f) (Spines.convRen c ρ) rule support
  obtain ⟨_, j, z⟩ := h.pull (valid f) k y
  exact ⟨_, _, j, .prod (back x) z newRule⟩

theorem criterion (ok : Condition P) : EP P ↔ Pair.Test P := by
  refine ⟨Pair.necessary, fun test => Repair.criterion.mpr ?_⟩
  intro Γ A b B C s _ _ g r h
  obtain ⟨_, _, a, d, rule⟩ := Pair.form h
  obtain ⟨U, _, k, c, w⟩ :=
    Companion.sorted (Companion.obtainOne test g) (Subject.sound d) (.red r)
  obtain ⟨E, _, e, y⟩ := rebuild ok test a d w c rule
  exact ⟨E, _, c.trans (.red e), .reduce rfl k e, y⟩

end FrontierResearch.NormalDomain
