import FrontierResearch.ExtraArgument.Literal.Decode

/-!
Adapt the reduction-only checker in FrontierResearch.Certify. Check each
closed abbreviation once. During comparison stop at matching subterms.
A failed check says nothing about typability.
-/
namespace FrontierResearch.ExtraArgument.Literal
open Tm Regular
open Delay (P)

private def lookup : List Term → Nat → Option Term
  | [], _ => none
  | A :: _, 0 => some (A.ren Nat.succ)
  | _ :: Γ, i+1 => (lookup Γ i).map (ren Nat.succ)

private def same : Term → Term → Bool
  | var i, var j | sort i, sort j => i == j
  | pi A B, pi X Y | lam A B, lam X Y | app A B, app X Y => same A X && same B Y
  | _, _ => false

private def head (l : Table) : Nat → Term → Term
  | 0, m => m
  | k+1, sort (i+1) =>
    match l[i]? with
    | some (u,_) => head l k u
    | none => sort (i+1)
  | k+1, app f a =>
    match head l k f with
    | lam _ b => head l k (b.inst a)
    | g => app g a
  | _+1, m => m

private def agree (l : Table) : Nat → Term → Term → Bool
  | 0, a, b => same a b
  | k+1, a, b =>
    same a b ||
    match head l 24 a, head l 24 b with
    | pi A B, pi X Y | lam A B, lam X Y | app A B, app X Y => agree l k A X && agree l k B Y
    | x, y => same x y

private def isLam : Term → Bool
  | lam _ _ => true
  | _ => false

def check (l : Table) : Nat → List Term → Term → Option Term
  | 0, _, _ => none
  | _+1, Γ, var i => lookup Γ i
  | _+1, _, sort 0 => some s
  | _+1, _, sort (i+1) => l[i]?.map Prod.snd
  | k+1, Γ, pi A B => do
    let p ← check l k Γ A
    guard (same (head l 24 p) s)
    let q ← check l k (A :: Γ) B
    guard (same (head l 24 q) s)
    return s
  | k+1, Γ, lam A b => do
    let p ← check l k Γ A
    guard (same (head l 24 p) s)
    let B ← check l k (A :: Γ) b
    if isLam b then return pi A B
    else
      let q ← check l k (A :: Γ) B
      guard (same (head l 24 q) s)
      return pi A B
  | k+1, Γ, app f a => do
    let t ← check l k Γ f
    let pi A B := head l 24 t | none
    let X ← check l k Γ a
    guard (agree l 18 A X)
    return B.inst a

def insertName (l : Table) (m : Term) : Option Table := do
  let A ← check l 36 [] m
  guard (fits l.length m && fits l.length A)
  return l ++ [(m,A)]

def build (ms : List Term) := ms.foldlM insertName ([] : Table)

variable {φ : Env} {l : Table} {Γ : List Term} {m T : Term}

private theorem lookup_ok (g : Means l φ) {i} (p : lookup Γ i = some T) :
    Lookup (Γ.map (read φ)) i (read φ T) := by
  induction Γ generalizing i T with
  | nil => cases i <;> cases p
  | cons A Γ ih =>
    cases i with
    | zero => cases p; rw [readRen g.closed]; exact .zero
    | succ j =>
      simp only [lookup, Option.map_eq_some_iff] at p
      obtain ⟨_, q, rfl⟩ := p
      rw [readRen g.closed]
      exact .succ (ih q)

private theorem same_ok {a b : Term} (p : same a b = true) : a = b := by
  induction a generalizing b <;> cases b <;>
    simp only [same, Bool.and_eq_true, beq_iff_eq] at p <;>
    first | contradiction | (cases p; rfl) | (obtain ⟨h,k⟩ := p; congr 1 <;> solve_by_elim)

private theorem head_ok (g : Means l φ) (k : Nat) (a : Term) :
    Red (read φ a) (read φ (head l k a)) := by
  induction k generalizing a with
  | zero => exact .refl
  | succ k ih =>
    cases a with
    | sort i =>
      cases i with
      | zero => exact .refl
      | succ i =>
        rw [head]
        cases e : l[i]? with
        | none => exact .refl
        | some entry =>
          obtain ⟨u,t⟩ := entry
          rw [read, (g.entries e).2.2.1]
          exact ih u
    | app f a =>
      apply Red.trans (.app (ih f) (Red.refl (t := read φ a)))
      rw [head]
      cases head l k f with
      | lam A b =>
        have t := ih (b.inst a)
        rw [readInst g.closed] at t
        exact .trans .beta t
      | _ => exact .refl
    | _ => exact .refl

private def Join (φ : Env) (x y : Term) := ∃ u, Red (read φ x) u ∧ Red (read φ y) u

private theorem equalJoin {a b : Term} (φ : Env) (p : same a b = true) : Join φ a b := by
  cases same_ok p
  exact ⟨_, .refl, .refl⟩

private theorem join_ok (g : Means l φ) {k : Nat} {a b : Term} (p : agree l k a b = true) :
    Join φ a b := by
  induction k generalizing a b with
  | zero => exact equalJoin _ p
  | succ k ih =>
    rw [agree] at p
    rcases Bool.or_eq_true_iff.mp p with q | q
    · exact equalJoin _ q
    suffices Join φ (head l 24 a) (head l 24 b) by
      obtain ⟨_, x, y⟩ := this
      exact ⟨_, (head_ok g _ _).trans x, (head_ok g _ _).trans y⟩
    generalize head l 24 a = x, head l 24 b = y at q ⊢
    cases x <;> cases y <;> try exact equalJoin _ q
    all_goals
      obtain ⟨qx, qy⟩ := Bool.and_eq_true_iff.mp q
      obtain ⟨_, p₁,p₂⟩ := ih qx
      obtain ⟨_, p₃,p₄⟩ := ih qy
      first | exact ⟨_, .app p₁ p₃, .app p₂ p₄⟩
            | exact ⟨_, .lam p₁ p₃, .lam p₂ p₄⟩
            | exact ⟨_, .pi p₁ p₃, .pi p₂ p₄⟩

private theorem sorted (g : Means l φ) {Δ : List Loop.Term} {a : Loop.Term}
    (h : R P Δ a (read φ T)) (q : same (head l 24 T) s = true) : R P Δ a Loop.s := by
  have r := head_ok g 24 T
  rw [same_ok q, s, read, g.star] at r
  exact .reduce rfl h r

private theorem runSome {α β : Type} {x : Option α} {f : α → Option β} {b}
    (h : (x >>= f) = some b) : ∃ y, x = some y ∧ f y = some b :=
  Option.bind_eq_some_iff.mp h

private theorem requireTrue {p : Bool} {u} (q : (guard p : Option Unit) = some u) : p = true := by
  cases p <;> first | rfl | cases q

private theorem infer {k} (g : Means l φ) (v : Valid P .only (Γ.map (read φ)))
    (h : check l k Γ m = some T) :
    R P (Γ.map (read φ)) (read φ m) (read φ T) ∧
    (isLam m = true → R P (Γ.map (read φ)) (read φ T) Loop.s) := by
  induction k generalizing Γ m T with
  | zero => cases h
  | succ k ih =>
    cases m with
    | var i => exact ⟨v.vars (lookup_ok g h), by intro e; cases e⟩
    | sort i =>
      refine ⟨?_, by intro e; cases e⟩
      cases i with
      | zero => cases h; rw [s, read, g.star]; exact v.sorts trivial
      | succ i =>
        simp only [check, Option.map_eq_some_iff] at h
        obtain ⟨⟨u,A⟩, hl, rfl⟩ := h
        have d := (g.entries hl).2.2.2
        apply TypeEquation.inContext d v
        rcases regular (Subject.sound d) with ⟨_, e⟩ | ⟨_, t⟩
        · rw [e]; exact fun _ => rfl
        · exact TypeEquation.closed t
    | pi A B =>
      refine ⟨?_, by intro e; cases e⟩
      rw [check] at h
      obtain ⟨_, a, h⟩ := runSome h
      obtain ⟨_, p, h⟩ := runSome h
      have ha := sorted g (ih v a).1 (requireTrue p)
      obtain ⟨_, b, h⟩ := runSome h
      obtain ⟨_, q, h⟩ := runSome h
      cases h
      rw [s, read, g.star]
      exact .prod ha (sorted g (ih (Γ := A :: Γ) (v.extend ha) b).1 (requireTrue q)) trivial
    | lam A b =>
      rw [check] at h
      obtain ⟨_, a, h⟩ := runSome h
      obtain ⟨_, p, h⟩ := runSome h
      have ha := sorted g (ih v a).1 (requireTrue p)
      obtain ⟨B, body, h⟩ := runSome h
      have w := v.extend ha
      obtain ⟨u, gB⟩ := ih (Γ := A :: Γ) w body
      suffices T = pi A B ∧ R P (read φ A :: Γ.map (read φ)) (read φ B) Loop.s by
        obtain ⟨rfl, t⟩ := this
        have prod := Has.prod (u := ()) ha t trivial
        exact ⟨.abs u prod, fun _ => prod⟩
      split at h
      · cases h; exact ⟨rfl, gB (by assumption)⟩
      · obtain ⟨_, t, h⟩ := runSome h
        obtain ⟨_, q, h⟩ := runSome h
        cases h
        exact ⟨rfl, sorted g (ih (Γ := A :: Γ) w t).1 (requireTrue q)⟩
    | app f a =>
      refine ⟨?_, by intro e; cases e⟩
      rw [check] at h
      obtain ⟨t, d, h⟩ := runSome h
      have hf := Has.reduce rfl (ih v d).1 (head_ok g 24 t)
      cases e : head l 24 t <;> rw [e] at h <;> try cases h
      rw [e] at hf
      obtain ⟨_, y, h⟩ := runSome h
      obtain ⟨_, p, h⟩ := runSome h
      cases h
      obtain ⟨_, u, w⟩ := join_ok g (requireTrue p)
      rw [readInst g.closed]
      exact .app (.reduce rfl hf (.pi u .refl)) (.reduce rfl (ih v y).1 w)

theorem sound {k} (g : Means l φ) (v : Valid P .only (Γ.map (read φ)))
    (h : check l k Γ m = some T) : R P (Γ.map (read φ)) (read φ m) (read φ T) :=
  (infer g v h).1

theorem built {ms : List Term} (h : build ms = some l) : ∃ φ, Means l φ := by
  suffices ∀ ns : List Term, ∀ a : Table, ∀ ψ, Means a ψ →
      ns.foldlM insertName a = some l → ∃ φ, Means l φ from this ms [] _ empty h
  intro ns
  induction ns with
  | nil => intro a ψ g eq; cases eq; exact ⟨_, g⟩
  | cons m ns ih =>
    intro a ψ g eq
    rw [List.foldlM_cons, insertName] at eq
    obtain ⟨l', d, q⟩ := runSome eq
    obtain ⟨_, checkM, z⟩ := runSome d
    obtain ⟨_, both, z⟩ := runSome z
    cases z
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (requireTrue both)
    exact ih _ _ (g.more x y (sound g ⟨fun t => .ax t, fun t => by cases t⟩ checkM)) q

end FrontierResearch.ExtraArgument.Literal
