import DomainLocate

namespace FrontierResearch.DomainLists
open Tm Regular Uniqueness SortPaths SortRecovery
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m a A B C X Y T U V : Tm S} {p q r s t i j : S} {xs ys : List S}


variable {n k : Nat}

/-- Follow bodies and function positions only. The index counts
    written lambdas left over after cancelling applications. -/
inductive Spine : Tm S → Nat → Prop where
  | base {s : S} : Spine (sort s) 0
  | prod {A B : Tm S} : Spine (pi A B) 0
  | intro {A m : Tm S} {n : Nat} : Spine m n → Spine (lam A m) (n + 1)
  | call {m a : Tm S} {n : Nat} : Spine m (n + 1) → Spine (app m a) n

inductive Layers : Tm S → Nat → Prop where
  | endAt {s : S} : Layers (sort s) 0
  | more {A B : Tm S} {n : Nat} : Layers B n → Layers (pi A B) (n + 1)

theorem Layers.red (h : Layers T n) (d : Red T U) : Layers U n := by
  induction h generalizing U with
  | endAt => cases d.fromSort; exact .endAt
  | more _ ih =>
    obtain ⟨_, _, rfl, _, k⟩ := d.pi_inv
    exact .more (ih k)

theorem Layers.sub (h : Layers T n) (σ : Nat → Tm S) : Layers (T.sub σ) n := by
  induction h generalizing σ with
  | endAt => exact .endAt
  | more _ ih => exact .more (ih _)

theorem Layers.eq (h : Layers T n) (g : Layers T k) : n = k := by
  induction h generalizing k with
  | endAt => cases g; rfl
  | more _ ih => cases g with | more x => exact congrArg Nat.succ (ih x)

theorem Record.layers (h : Record P q Γ U xs) : Layers U xs.length := by
  induction h with
  | endAt => exact .endAt
  | more _ _ ih => exact .more ih

/-- A spine fixes the literal depth of every R assignment. -/
theorem Spine.layers (h : Spine m n) (r : R P Γ m T) : Layers T n := by
  induction h generalizing Γ T with
  | base =>
    obtain ⟨_, e⟩ := constantTerm r (.inl ⟨_, rfl⟩)
    cases e
    exact .endAt
  | prod =>
    obtain ⟨_, e⟩ := constantTerm r (.inr ⟨_, _, rfl⟩)
    cases e
    exact .endAt
  | intro _ ih =>
    obtain ⟨_, _, d, x, _⟩ := Repair.generation r
    exact (Layers.more (ih x)).red d
  | call _ ih =>
    obtain ⟨_, _, f, _, d⟩ := Pair.appInv r
    cases ih f with
    | more w => exact (w.sub _).red d

theorem split (r : R P Γ m T) (d : D P Γ m U) (bad : ¬ Conv T U) : ∃ n, Spine m n := by
  induction m generalizing Γ T U with
  | var =>
    cases view (Subject.sound r) with
    | varAt x c =>
      cases view d with
      | varAt y e =>
        cases lookupEq x y
        exact (bad (c.symm.trans e)).elim
  | sort => exact ⟨_, .base⟩
  | pi => exact ⟨_, .prod⟩
  | lam A m _ ih =>
    obtain ⟨_, _, l, z, _⟩ := Repair.generation r
    cases view d with
    | abs w _ c =>
      obtain ⟨n, g⟩ := ih z w (fun y => bad ((Conv.red l).symm.trans ((piCod _ y).trans c)))
      exact ⟨_, .intro g⟩
  | app f a ih _ =>
    obtain ⟨_, _, g, _, l⟩ := Pair.appInv r
    cases view d with
    | app w _ c =>
      obtain ⟨n, h⟩ := ih g w (fun y =>
        bad ((Conv.red l).symm.trans ((convSub (piParts y).2 _).trans c)))
      cases n with
      | zero => cases h.layers g
      | succ n => exact ⟨_, .call h⟩

theorem Tail.distinct (h : Tail p q T U) (ne : p ≠ q) : ¬ Conv T U := by
  intro e
  induction h with
  | endAt => exact ne (sortEq e)
  | next _ ih => exact ih (piParts e).2

theorem Critical.deep (h : Critical P Γ A m) : ∃ k, Spine (lam A m) (k + 2) := by
  obtain ⟨_, _, _, _, _, _, _, xs, _, _, _, x, _, _, _, tail, _, y, _, _, _, r, w⟩ := h
  obtain ⟨n, b⟩ := split x (Subject.sound y) (Tail.distinct tail w.ne.1)
  have e := (b.layers y).eq r.layers
  have g := w.long.1
  simp only [List.length_cons] at g
  cases n with
  | zero => omega
  | succ n => exact ⟨_, .intro b⟩

end FrontierResearch.DomainLists
