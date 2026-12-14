import DomainPaths

namespace FrontierResearch.DomainLists
open Tm Regular Uniqueness SortPaths SortRecovery
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m a A B C X Y T U V : Tm S} {p q r s t i j : S} {xs ys : List S}

/-- Record actual domain typings so the very same product chain
    can be re-formed from another sequence of outputs. -/
inductive Record (P : Spec S) (q : S) : List (Tm S) → Tm S → List S → Prop where
  | endAt {Γ : List (Tm S)} : Valid P .only Γ → Record P q Γ (sort q) []
  | more {Γ : List (Tm S)} {A B : Tm S} {i : S} {xs : List S} :
      R P Γ A (sort i) → Record P q (A :: Γ) B xs →
      Record P q Γ (pi A B) (i :: xs)

theorem Record.build (h : Record P q Γ B xs) (w : Forms P q xs s) : R P Γ B (sort s) := by
  induction h generalizing s with
  | endAt v => cases w with | ax a => exact v.sorts a
  | more d _ ih => cases w with | more f g => exact .prod d (ih g) f

/-- Undo a domain reduction in an ordinary typing. -/
theorem returnUnder (d : R P Γ A (sort s)) (e : Red A X)
    (g : D P (X :: Γ) B (sort t)) : D P (A :: Γ) B (sort t) := by
  have y := Subject.sound d
  have x := Subject.reduction y e
  have k : MapTo P .ordinary (X :: Γ) (A :: Γ) var := by
    refine ⟨(valid y).extend y, ?_⟩
    intro j C l
    rw [sub_id]
    cases l with
    | zero => exact .conv rfl (.start y) (.wk x y) (.red (e.ren _))
    | succ a => exact .wk ((valid y).vars a) y
  simpa only [sub_id] using transport g k

/-- U has the written domains of T, and the terminal sort of the
    second typing. V need only be convertible to U. -/
theorem read (z : Tail p q T U) (d : R P Γ T (sort s))
    (v : D P Γ V (sort t)) (e : Conv U V) :
    ∃ xs ys, Forms P p xs s ∧ Forms P q ys t ∧ Match P xs ys ∧ Record P q Γ U xs := by
  induction z generalizing Γ V s t with
  | endAt =>
    obtain ⟨_, l, r⟩ := e.join
    cases l.fromSort
    cases view (Subject.sound d) with
    | ax a c =>
      cases sortEq c
      cases view (Subject.reduction v r) with
      | ax b h =>
        cases sortEq h
        exact ⟨[], [], .ax a, .ax b, .nil, .endAt (valid d)⟩
  | next _ ih =>
    obtain ⟨_, _, f, g, r⟩ := Pair.form d
    obtain ⟨_, l, u⟩ := e.join
    obtain ⟨_, _, rfl, j, k⟩ := l.pi_inv
    cases view (Subject.reduction v u) with
    | prod x y w c =>
      cases sortEq c
      obtain ⟨_, _, h, z, m, a⟩ := ih g (returnUnder f j y) (.red k)
      exact ⟨_, _, .more r h, .more w z, .cons (joint (Subject.sound f) x (.red j)) m,
        .more f a⟩

/-- Only the first domain is allowed to use either input sort.
    The remaining domains stay literally as in the R assignment. -/
theorem rebuild (ok : CompatibleLists P) (j : Joint P p q)
    (z : Tail p q B U) (e : Conv U C)
    (d : R P Γ (pi A B) (sort s)) (w : D P Γ (pi A C) (sort t))
    (recover : ∀ ⦃i j⦄, R P Γ A (sort i) → D P Γ A (sort j) → R P Γ A (sort j)) :
    ∃ v, R P Γ (pi A U) (sort v) := by
  obtain ⟨_, _, a, b, f⟩ := Pair.form d
  cases view w with
  | prod x y r _ =>
    obtain ⟨_, _, h, k, m, saved⟩ := read z b y e
    obtain ⟨_, l | l⟩ := ok j (joint (Subject.sound a) x (.red .refl)) m (.more f h) (.more r k)
    · exact ⟨_, (Record.more a saved).build l⟩
    · exact ⟨_, (Record.more (recover a x) saved).build l⟩

end FrontierResearch.DomainLists
