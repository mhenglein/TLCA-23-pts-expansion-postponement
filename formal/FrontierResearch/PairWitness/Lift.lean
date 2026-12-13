import FrontierResearch.PairWitness.Fork

namespace FrontierResearch.PairWitness
open Tm Regular FiniteTable
open Guard (changeSort)
open Erasing (One)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e : S} {A b a I X : Tm S}

/-- Two fresh sorts. Even when every old p has a rule (p,e,e),
    there is no such rule for r. -/
abbrev Larger (S : Type u) := Option (Option S)
def old (s : S) : Larger S := some (some s)
abbrev last : Larger S := some none
abbrev testSort : Larger S := none

def extend (P : Spec S) (e : S) : Spec (Larger S) where
  ax
    | some (some s), some (some t) => P.ax s t
    | none, none => True
    | _, _ => False
  rule
    | some (some s), some (some t), some (some u) => P.rule s t u
    | some (some s), some (some t), some none => s = e ∧ t = e
    | none, some none, some (some u) => u = e
    | some none, some (some t), some (some u) => t = e ∧ u = e
    | _, _, _ => False

def project (e : S) : Larger S → S
  | some (some s) => s
  | _ => e

private theorem projectAx (d : P.ax e e) {s t} (h : (extend P e).ax s t) :
    P.ax (project e s) (project e t) := by
  rcases s with _ | (_ | s) <;> rcases t with _ | (_ | t) <;>
    first | exact d | exact h | cases h

private theorem projectRule (d : P.rule e e e) {s t u} (h : (extend P e).rule s t u) :
    P.rule (project e s) (project e t) (project e u) := by
  rcases s with _ | (_ | s) <;> rcases t with _ | (_ | t) <;>
    rcases u with _ | (_ | u) <;> simp only [extend, project] at h ⊢ <;>
    first | exact h | contradiction | (obtain ⟨rfl, rfl⟩ := h; exact d) | (cases h; exact d)

theorem gate (z : P.ax e e) (w : P.rule e e e) :
    Gate (extend P e) (old e) last testSort where
  base := z
  start := trivial
  only := by intro t h; cases t with | none => rfl | some => cases h
  force := by
    rintro (_ | (_ | t)) (_ | (_ | u)) h <;> first | rfl | cases h
  terminal := by rintro (_ | (_ | t)) h <;> cases h
  left := rfl
  right := ⟨rfl, rfl⟩
  self := w
  other := ⟨rfl, rfl⟩
  cod := by
    rintro (_ | (_ | s)) (_ | (_ | t)) h <;> try cases h
    simp_all [old]

theorem embed (e : S) (d : R P Γ b A) :
    R (extend P e) (Γ.map (changeSort old)) (changeSort old b) (changeSort old A) :=
  translate old (fun h => h) (fun h => h) d

theorem one {m n : Tm S} (h : One m n) :
    One (changeSort old m) (changeSort old n) := by
  induction h with
  | beta => rw [Guard.instanceEq]; exact .beta
  | funPos _ i => exact .funPos i
  | arg _ i => exact .arg i
  | ann _ i => exact .ann i
  | body _ i => exact .body i
  | dom _ i => exact .dom i
  | cod _ i => exact .cod i

theorem hideMap (e : S) (A b a : Tm S) :
    changeSort old (hide e A b a) =
      hide (old e) (changeSort old A) (changeSort old b) (changeSort old a) := by
  simp only [hide, box, up, changeSort, Guard.renames]

theorem projectRecover (z : P.ax e e) (w : P.rule e e e)
    (d : HeadCall.Recover (extend P e) (Γ.map (changeSort old)) (changeSort old X)) :
    HeadCall.Recover P Γ X := by
  obtain ⟨_, f, _, y⟩ := d
  have k := translate (Q := P) (project e) (projectAx z) (projectRule w) y
  have m := Guard.reduces (project e) f
  have inv (x : Tm S) := roundTrip (g := project e) (f := old) x (fun _ _ => rfl)
  have eq : changeSort (project e) ∘ changeSort old = id := funext inv
  rw [List.map_map, eq, List.map_id] at k
  rw [inv] at m
  exact ⟨_, m, _, k⟩

theorem restrict (z : P.ax e e) (w : P.rule e e e)
    (t : Test (extend P e) (old e) last testSort)
    (i : R P Γ I (sort e)) (u : R P Γ (hide e A b a) (sort e))
    (d : One I (b.inst a)) : HeadCall.Recover P Γ (b.inst a) := by
  have g := gate z w
  have l := embed e i
  have s := (valid l).sorts g.base
  have v := Has.prod s (.wk l s) g.other
  have h := embed e u
  rw [hideMap] at h
  have j := one d
  rw [Guard.instanceEq] at j
  obtain ⟨Y, f, y⟩ := (fork g v h j.red).mp (t v h j)
  rw [← Guard.instanceEq] at f
  exact projectRecover z w ⟨_, f, _, y⟩

end FrontierResearch.PairWitness
