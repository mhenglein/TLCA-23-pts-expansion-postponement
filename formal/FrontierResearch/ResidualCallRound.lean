import FrontierResearch.ResidualCallSite

namespace FrontierResearch.ResidualCall
open Tm Regular
universe u
variable {S : Type u} {p q s t : S} {A B M : Tm S} {u v a b c f g h m n r x y z : Tm S}
  {i j k l : Nat}

inductive Round (M : Tm S) : Tm S → Tm S → Prop where
  | nil {m : _} : Round M m m
  | one {A n x y : _} : Site A M n → Site A.full x y → Round M x y
  | join {x y z : _} : Round M x y → Round M y z → Round M x z

theorem Round.red (s : Round M x y) : Red x y := by
  induction s with
  | nil => exact .refl
  | one _ j => exact j.event.one.red
  | join _ _ l r => exact l.trans r

theorem Round.map (s : Round M x y) (f g : Tm S → Tm S)
    (k : Source S → Source S)
    (p : ∀ {A n}, Site A M n → Site (k A) (f M) (f n))
    (q : ∀ {A x y}, Site A.full x y → Site (k A).full (g x) (g y)) :
    Round (f M) (g x) (g y) := by
  induction s with
  | nil => exact .nil
  | one i j => exact .one (p i) (q j)
  | join _ _ a b => exact .join a b

/-- Work inside out, including in the domain of a lambda about
    to disappear. Newly created redexes are left for the next round. -/
theorem round (m : Tm S) : Round m m (dev m) := by
  induction m with
  | var | sort => exact .nil
  | pi A B i j =>
    exact .join (i.map (fun v => pi v B) (fun v => pi v B) id (fun t => .dom t) (fun t => .dom t))
      (j.map (pi A) (pi (dev A)) (fun h => h.over [A])
        (fun t => .cod t) (fun t => by rw [Source.fullOver]; exact .cod t))
  | lam A b i j =>
    exact .join (i.map (fun v => lam v b) (fun v => lam v b) id (fun t => .ann t) (fun t => .ann t))
      (j.map (lam A) (lam (dev A)) (fun h => h.over [A])
        (fun t => .body t) (fun t => by rw [Source.fullOver]; exact .body t))
  | app f a i j =>
    have g := Round.join
      (i.map (fun v => app v a) (fun v => app v a) id (fun t => .fn t) (fun t => .fn t))
      (j.map (app f) (app (dev f)) id (fun t => .arg t) (fun t => .arg t))
    cases f with
    | lam A b => exact .join g (.one .root .root)
    | _ => exact g

theorem Round.cut (s : Round M x y) {Q : Tm S → Prop} (a : Q x) (b : ¬ Q y) :
    ∃ A n u v, Site A M n ∧ Red x u ∧ Site A.full u v ∧ Red v y ∧ Q u ∧ ¬ Q v := by
  induction s with
  | nil => exact (b a).elim
  | one i j => exact ⟨_, _, _, _, i, .refl, j, .refl, a, b⟩
  | @join _ m _ i j l r =>
    by_cases h : Q m
    · obtain ⟨_, _, _, _, k, g, t, z, y, c⟩ := r h b
      exact ⟨_, _, _, _, k, i.red.trans g, t, z, y, c⟩
    · obtain ⟨_, _, _, _, k, g, t, z, y, c⟩ := l a h
      exact ⟨_, _, _, _, k, g, t, z.trans j.red, y, c⟩

end FrontierResearch.ResidualCall
