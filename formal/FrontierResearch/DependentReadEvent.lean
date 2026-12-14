import FrontierResearch.DependentReadPreserve

namespace FrontierResearch.DependentRead
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {e p q s t : S} {A B C L X M : Tm S}
  {u v a b c f g h m n r x y z : Tm S} {i j k l : Nat}

/-- One contraction with the actual annotation at its position.
    There is no shifting out of the intervening binders. -/
inductive Event (A : Tm S) : Tm S → Tm S → Prop where
  | root {b a : _} : Event A (app (lam A b) a) (b.inst a)
  | fn {f g a : _} : Event A f g → Event A (app f a) (app g a)
  | arg {f a b : _} : Event A a b → Event A (app f a) (app f b)
  | ann {L X b : _} : Event A L X → Event A (lam L b) (lam X b)
  | body {L b c : _} : Event A b c → Event A (lam L b) (lam L c)
  | dom {L X B : _} : Event A L X → Event A (pi L B) (pi X B)
  | cod {L B C : _} : Event A B C → Event A (pi L B) (pi L C)

theorem Event.one (u : Event A m n) : Erasing.One m n := by
  induction u with
  | root => exact .beta
  | fn _ j => exact .funPos j
  | arg _ j => exact .arg j
  | ann _ j => exact .ann j
  | body _ j => exact .body j
  | dom _ j => exact .dom j
  | cod _ j => exact .cod j

theorem Event.pass (u : Event A m n) (v : Allows P e A) : Pass P e m n := by
  induction u with
  | root => exact .beta v (.id _) (.id _)
  | fn _ j => exact .app j (.id _)
  | arg _ j => exact .app (.id _) j
  | ann _ j => exact .lam j (.id _)
  | body _ j => exact .lam (.id _) j
  | dom _ j => exact .pi j (.id _)
  | cod _ j => exact .pi (.id _) j

inductive Series (M : Tm S) : Tm S → Tm S → Prop where
  | nil {m : _} : Series M m m
  | one {A n x y : _} : Event A M n → Event (dev A) x y → Series M x y
  | join {x y z : _} : Series M x y → Series M y z → Series M x z

theorem Series.red (s : Series M x y) : Red x y := by
  induction s with
  | nil => exact .refl
  | one _ j => exact j.one.red
  | join _ _ l r => exact l.trans r

theorem Series.map (s : Series M x y) (f g : Tm S → Tm S)
    (p : ∀ {A n}, Event A M n → Event A (f M) (f n))
    (q : ∀ {A x y}, Event A x y → Event A (g x) (g y)) :
    Series (f M) (g x) (g y) := by
  induction s with
  | nil => exact .nil
  | one i j => exact .one (p i) (q j)
  | join _ _ a b => exact .join a b

/-- Work inside out, including in the domain of a lambda about
    to disappear. Newly created redexes are left for the next round. -/
theorem series (m : Tm S) : Series m m (dev m) := by
  induction m with
  | var | sort => exact .nil
  | pi A B i j =>
    exact .join (i.map (fun v => pi v B) (fun v => pi v B) (fun t => .dom t) (fun t => .dom t))
      (j.map (pi A) (pi (dev A)) (fun t => .cod t) (fun t => .cod t))
  | lam A b i j =>
    exact .join (i.map (fun v => lam v b) (fun v => lam v b) (fun t => .ann t) (fun t => .ann t))
      (j.map (lam A) (lam (dev A)) (fun t => .body t) (fun t => .body t))
  | app f a i j =>
    have g := Series.join
      (i.map (fun v => app v a) (fun v => app v a) (fun t => .fn t) (fun t => .fn t))
      (j.map (app f) (app (dev f)) (fun t => .arg t) (fun t => .arg t))
    cases f with
    | lam A b => exact .join g (.one .root .root)
    | _ => exact g

theorem Series.cut (s : Series M x y) {Q : Tm S → Prop} (a : Q x) (b : ¬ Q y) :
    ∃ A n u v, Event A M n ∧ Red x u ∧ Event (dev A) u v ∧ Red v y ∧ Q u ∧ ¬ Q v := by
  induction s with
  | nil => exact (b a).elim
  | one i j => exact ⟨_, _, _, _, i, .refl, j, .refl, a, b⟩
  | @join _ m _ i j l r =>
    by_cases h : Q m
    · obtain ⟨_, _, _, _, k, g, t, z, y, c⟩ := r h b
      exact ⟨_, _, _, _, k, i.red.trans g, t, z, y, c⟩
    · obtain ⟨_, _, _, _, k, g, t, z, y, c⟩ := l a h
      exact ⟨_, _, _, _, k, g, t, z.trans j.red, y, c⟩

end FrontierResearch.DependentRead
