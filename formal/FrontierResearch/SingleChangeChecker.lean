import FrontierResearch.SingleChangeFeed

namespace FrontierResearch.SingleChange
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p t : S}
  {a b g m n T U L : Tm S}
  {i j r : Nat}
  {k l : Nat → Bool} {d : Tm S}
open NormalTelescope (Tel Rules)
open NormalTelescope (prod dummy)
open NormalReturn (arr)
variable {h : Nat}
variable {n : Nat} {W : Tm S}
open NormalTelescope (check checkSorted dummySort anywhere)
open TwinStream (Head)
open NormalTelescope (wrap)
variable {I J : Tm S}

def tag (e : S) (I m : Tm S) :=
  pi (check e I) (app (var 0) (sh (wrap e m)))

theorem oldTag (r : Rules P e) (x : R P Γ I (sort e)) (d : R P Γ m I) :
    R P Γ (tag e I m) (sort e) := by
  have v := checkSorted r x
  have u := Has.abs (Has.wk d ((valid x).sorts r.ax)) (dummySort r x)
  exact .prod v (.app (.start v) (.wk u v)) (r.rule _)

theorem newTag (r : Rules P e) (v : Valid P .only Γ) (n : NF m)
    (d : SomeSort P Γ (tag e I m)) : ∃ U p, R P Γ m U ∧ R P Γ U (sort p) := by
  obtain ⟨_, _, k, y⟩ := d
  obtain ⟨_, _, rfl, _, b⟩ := k.pi_inv
  have w : NF (app (var 0) (sh (wrap e m))) :=
    .app .var ((NF.lam NF.sort (n.ren _)).ren _) (by intro _ _ eq; cases eq)
  cases w.frozen b
  obtain ⟨_, z⟩ := codomain y
  obtain ⟨_, _, _, u, _⟩ := Pair.appInv z
  obtain ⟨_, _, _, l, h, i⟩ := ContextForce.sortedBody (m := m) r.ax
    (ContextForce.drop v ⟨_, .refl, _, u⟩)
  cases n.frozen l
  exact ⟨_, _, h, i⟩

def probe (e : S) (Γ : List (Tm S)) (L I : Tm S) :=
  pi L (prod Γ (tag e I (app (spine Γ) (sort e))))

def decl (Γ : List (Tm S)) (L W : Tm S) := arr L (prod Γ W)

theorem oldProbe (r : Rules P e) (l : R P [] L (sort e)) (x : R P Γ I (sort e)) :
    R P [] (pi (decl Γ L (dummy e I)) (probe e Γ L I)) (sort e) := by
  have a := dummySort r x
  have g := run r l a
  have t := Has.app g ((valid g).sorts r.ax)
  rw [inst_ren_succ] at t
  have y := oldTag r (longer (valid g) x) t
  have z := arrow r l (packClosed r a)
  exact .prod z (.prod (anywhere l (Tel.nil.valid.extend z)) (pack r (valid x) y)
    (r.rule _)) (r.rule _)

theorem readProbe (r : Rules P e) (l : R P [] L (sort e)) (x : R P Γ I (sort e))
    (w : R P Γ W (sort e)) (p : Red I J) (h : Head W (dummy e J))
    (d : SomeSort P [decl Γ L W] (probe e Γ L I)) : SomeSort P Γ J := by
  have v := pairValid r l (packClosed r w)
  have y := unpack (Γ := [L]) (Tel.nil.valid.extend l)
    (Tel.nil.valid.extend (arrow r l (packClosed r w))) (T := prod Γ
      (tag e I (app (spine Γ) (sort e)))) d
  have a := unpack (valid w) v y
  obtain ⟨n, u⟩ := spineNF (valid w)
  obtain ⟨_, _, t, b⟩ := newTag r (concat (valid w) v) (.app n .sort u) a
  obtain ⟨_, _, g, _, m⟩ := Pair.appInv t
  obtain ⟨_, _, eq, _, k⟩ := (h.factor (origin r l w g)).pi_inv
  cases eq
  have j := k.sub (Tm.single (sort e))
  rw [← inst, inst_ren_succ] at j
  exact dropOlder r x p ⟨_, _, j.trans m, b⟩

end FrontierResearch.SingleChange
