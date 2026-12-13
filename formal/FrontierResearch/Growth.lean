import FrontierResearch.Budget

namespace FrontierResearch.Growth
open Tm Regular Budget
open Delay (P star)

def T := pi star star
def F := pi T star
def I := lam star (var 0)
def J := lam T (app (var 0) star)
def X := app J I
def Y := app I star
def K (Z : Tm Unit) := pi star (pi (var 0) Z)

-- The two outer variables are v : K X and u : X, with u the newest.
def S : Tm Unit := app (var 0) I
def G := lam F (lam S (app (app (var 3) (app (var 1) I)) (var 0)))
def g := lam X (app (app (var 2) X) (var 0))

def chain (f : Tm Unit) : Nat → Tm Unit
  | 0 => var 0
  | n+1 => app f (chain f n)

def source (n : Nat) := lam (K X) (lam X (chain (app G J) n))
def result := pi (K X) (pi X X)

theorem expose (n : Nat) :
    dev (source n) = lam (K Y) (lam Y (chain g n)) := by
  suffices dev (chain (app G J) n) = chain g n by
    change lam (K Y) (lam Y (dev (chain (app G J) n))) = _
    rw [this]
  induction n with
  | zero => rfl
  | succ _ ih =>
    change app g (dev (chain (app G J) _)) = _
    rw [ih]; rfl

variable {Γ Δ : List (Tm Unit)} {m A B U : Tm Unit} {k : Nat}
private abbrev Z (Γ : List (Tm Unit)) (m A : Tm Unit) := Grade P Γ m A 0

private theorem typT (s : Z Γ star star) : Z Γ T star :=
  .prod (u := ()) s (.wk s s) trivial
private theorem typF (s : Z Γ star star) : Z Γ F star :=
  .prod (u := ()) (typT s) (.wk s (typT s)) trivial
private theorem typI (s : Z Γ star star) : Z Γ I T :=
  .abs (.start s) (typT s)
private theorem typJ (s : Z Γ star star) : Z Γ J F :=
  .abs (.app (B := star) (.start (typT s)) (.wk s (typT s))
    (.other (by intro _ _ e; cases e))) (typF s)
private theorem typX (s : Z Γ star star) : Z Γ X star :=
  .app (B := star) (typJ s) (typI s) (.direct (h := 0) rfl .refl)
private theorem typY (s : Z Γ star star) : Z Γ Y star :=
  .app (B := star) (typI s) s (.direct (h := 0) rfl .refl)

private theorem typKX (s : Z Γ star star) : Z Γ (K X) star :=
  .prod (u := ()) s (.prod (u := ()) (.start s) (.wk (.wk (typX s) s) (.start s)) trivial) trivial
private theorem typKY (s : Z Γ star star) : Z Γ (K Y) star :=
  .prod (u := ()) s (.prod (u := ()) (.start s) (.wk (.wk (typY s) s) (.start s)) trivial) trivial

private theorem initial : Z [] star star := .ax trivial
private theorem typG : Z [X,K X] G (pi F (pi S X)) := by
  have v := typKX initial
  have x := typX (.wk initial v)
  have s : Z [X,K X] star star := .wk (.wk initial v) x
  have f := typF s
  have d : Z [F,X,K X] S star :=
    .app (B := star) (.start f) (.wk (typI s) f) (.other (by intro _ _ e; cases e))
  have w : Z [S,F,X,K X] (var 3) (K X) := .wk (.wk (.wk (.start v) x) f) d
  have a : Z [S,F,X,K X] (app (var 3) (app (var 1) I)) (pi (app (var 1) I) X) :=
    .app (B := pi (var 0) X) w (.wk d d) (.other (by intro _ _ e; cases e))
  exact .abs (.abs (.app (B := X) a (.start d) (.other (by intro _ _ e; cases e)))
      (.prod (u := ()) d (.wk (.wk (typX s) f) d) trivial))
    (.prod (u := ()) f (.prod (u := ()) d (.wk (.wk (typX s) f) d) trivial) trivial)

/-- The displayed proof needs no assigned-type reduction, even in a premise. -/
theorem input (n : Nat) : Grade P [] (source n) result 0 := by
  have v := typKX initial
  have x := typX (.wk initial v)
  have s : Z [X,K X] star star := .wk (.wk initial v) x
  have a : Z [X,K X] (app G J) (pi X X) :=
    .app (B := pi S X) typG (typJ s) (.direct (h := 0) rfl .refl)
  have b : Z [X,K X] (chain (app G J) n) X := by
    induction n with
    | zero => exact .start x
    | succ _ ih => exact .app (B := X) a ih (.other (by intro _ _ e; cases e))
  have p : Z [K X] (pi X X) star := .prod (u := ()) x (.wk x x) trivial
  exact .abs (.abs b p) (.prod (u := ()) v p trivial)

private theorem typg : Z [Y,K Y] g (pi Y Y) := by
  have v := typKY initial
  have y := typY (.wk initial v)
  have x := typX (.wk (.wk initial v) y)
  have w : Z [X,Y,K Y] (var 2) (K Y) := .wk (.wk (.start v) y) x
  have a : Z [X,Y,K Y] (app (var 2) X) (pi X Y) :=
    .app (B := pi (var 0) Y) w (.wk x x) (.other (by intro _ _ e; cases e))
  exact .reduce (.abs (.app (B := Y) a (.start x) (.other (by intro _ _ e; cases e)))
    (.prod (u := ()) x (.wk (.wk y y) x) trivial)) (.pi .beta .refl)

theorem upper (n : Nat) : Grade P [] (dev (source n)) (dev result) n := by
  rw [expose]
  have v := typKY initial
  have y := typY (.wk initial v)
  have b : Grade P [Y,K Y] (chain g n) Y n := by
    induction n with
    | zero => exact .start y
    | succ n ih =>
      have d := Grade.app typg ih (.direct (h := 1) rfl .refl)
      rw [Nat.zero_add] at d
      exact d
  have p : Z [K Y] (pi Y Y) star := .prod (u := ()) y (.wk y y) trivial
  exact .abs (.abs b p) (.prod (u := ()) v p trivial)

-- This family passes a second round as well, with no further charge.
theorem second (n : Nat) :
    Grade P [] (dev (dev (source n))) (dev (dev result)) 0 := by
  rw [expose]
  have v : Z [] (K star) star :=
    .prod (u := ()) initial (.prod (u := ()) (.start initial)
      (.wk (.wk initial initial) (.start initial)) trivial) trivial
  have s : Z [K star] star star := .wk initial v
  have w : Z [star,K star] (var 1) (K star) := .wk (.start v) s
  have a : Z [star,K star] (app (var 1) Y) (pi star star) :=
    .reduce (.app (B := pi (var 0) star) w (typY (.wk s s))
      (.other (by intro _ _ e; cases e))) (.pi .beta .refl)
  have b : Z [star,K star] (dev (chain g n)) star := by
    induction n with
    | zero => exact .start s
    | succ _ ih =>
      exact .app (B := star) a ih (.other (by intro _ _ e; cases e))
  exact .abs (.abs b (typT s)) (.prod (u := ()) v (typT s) trivial)

private theorem varInv {i : Nat} (p : R P Γ (var i) U) (v : Lookup Γ i A) : Red A U := by
  generalize eq : var i = b at p
  induction p generalizing i A with
  | start =>
    cases eq
    cases v
    exact .refl
  | reduce _ _ r ih => exact (ih v eq).trans r
  | @wk _ m _ _ _ _ _ ih _ =>
    cases m with
    | var j =>
      change var i = var (j+1) at eq
      cases eq
      cases v with
      | succ l => exact (ih l rfl).ren _
    | _ => cases eq
  | conv bad => cases bad
  | _ => cases eq

private theorem appInv {f a : Tm Unit} (h : R P Γ (app f a) U) :
    ∃ A B, R P Γ f (pi A B) ∧ R P Γ a A ∧ Red (B.inst a) U := by
  generalize eq : app f a = b at h
  induction h generalizing f a with
  | app x y => cases eq; exact ⟨_, _, x, y, .refl⟩
  | reduce _ _ r ih =>
    obtain ⟨_, _, x, y, d⟩ := ih eq
    exact ⟨_, _, x, y, d.trans r⟩
  | @wk _ m _ _ _ _ z ih _ =>
    cases m with
    | app _ _ =>
      change app f a = app _ _ at eq
      cases eq
      obtain ⟨_, _, x, y, d⟩ := ih rfl
      have r := d.ren Nat.succ
      rw [ren_inst] at r
      exact ⟨_, _, .wk x z, .wk y z, r⟩
    | _ => cases eq
  | conv bad => cases bad
  | _ => cases eq


private theorem output (h : R P [Y,K Y] g (pi A B)) : Red Y B := by
  obtain ⟨_, _, r, b, _⟩ := Repair.generation h
  obtain ⟨_, _, e, _, bc⟩ := r.pi_inv
  cases e
  obtain ⟨_, _, p, _, rb⟩ := appInv b
  obtain ⟨_, _, w, _, rp⟩ := appInv p
  have vw : Red (K Y) _ := varInv w (.succ (.succ .zero))
  obtain ⟨_, _, e, _, rc⟩ := vw.pi_inv
  cases e
  have t : Red (pi X Y) _ := (rc.sub (single X)).trans rp
  obtain ⟨_, _, e, _, ry⟩ := t.pi_inv
  cases e
  exact ((ry.sub (single (var 0))).trans rb).trans bc

private theorem argType {n : Nat} (h : R P [Y,K Y] (chain g n) U) : Red Y U := by
  cases n with
  | zero => exact varInv h .zero
  | succ _ =>
    obtain ⟨_, _, f, _, d⟩ := appInv h
    exact ((output f).sub _).trans d

-- Work with all renamings to account for every placement of weakening.
private abbrev Into (Γ Δ : List (Tm Unit)) (ρ : Nat → Nat) :=
  MapTo P .only Γ Δ (fun i => var (ρ i))

private theorem binder {ρ : Nat → Nat} (h : Grade P Γ m U k)
    (v : Into Γ Δ ρ) (eq : m.ren ρ = lam A B) :
    ∃ Γ' b V τ, Grade P Γ' b V k ∧ Into Γ' (A :: Δ) τ ∧ b.ren τ = B := by
  induction h generalizing ρ with
  | reduce _ _ ih => exact ih v eq
  | wk _ _ ih _ =>
    rw [ren_ren] at eq
    exact ih (ρ := fun i => ρ (i+1)) (tail (σ := fun i => var (ρ i)) v) eq
  | @abs Γ L b V _ _ _ hb hp =>
    rw [ren] at eq
    cases eq
    obtain ⟨_, d⟩ := domain (forget hp)
    have w := extend v (transport d v)
    have l : lift (fun i => (var (ρ i) : Tm Unit)) = fun i => var (under ρ i) := by
      funext i; cases i <;> rfl
    rw [l, ← ren_as_sub] at w
    exact ⟨_, _, _, _, hb, w, rfl⟩
  | _ => cases eq


private theorem costly {ρ : Nat → Nat} {f : Tm Unit} {j r : Nat}
    (use : Use f A j r) (ef : f.ren ρ = g) (c : Red Y (A.ren ρ)) : j+1 ≤ r := by
  cases use with
  | other impossible =>
    cases f with
    | lam _ _ => exact (impossible _ _ rfl).elim
    | _ => cases ef
  | @direct L _ h e p =>
    cases e
    cases h with
    | succ => omega
    | zero =>
      have d : L.ren ρ = X := (lam.inj ef).1
      have q : Red ((dev A).ren ρ) ((dev L).ren ρ) := p.ren ρ
      rw [← Development.renames, ← Development.renames, d] at q
      have bad : Red star Y := (Development.mono c).trans q
      cases bad.fromSort

private theorem countCalls {ρ : Nat → Nat} {n : Nat} (h : Grade P Γ m U k)
    (v : Into Γ [Y,K Y] ρ) (e : m.ren ρ = chain g n) : n ≤ k := by
  induction h generalizing ρ n with
  | reduce _ _ ih => exact ih v e
  | wk _ _ ih _ =>
    rw [ren_ren] at e
    exact ih (ρ := fun i => ρ (i+1)) (tail (σ := fun i => var (ρ i)) v) e
  | @app _ f a D _ _ _ _ _ ha use _ ih =>
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      obtain ⟨ef, ea⟩ := app.inj e
      have t : R P [Y,K Y] (a.ren ρ) (D.ren ρ) := by
        rw [ren_as_sub, ren_as_sub]
        exact transport (forget ha) v
      rw [ea] at t
      have high := costly use ef (argType t)
      have prev := ih v ea
      omega
  | _ => cases n <;> first | exact Nat.zero_le _ | cases e

/-- The bound holds for every result type, including every retyping by reduction. -/
theorem lower {n : Nat} (h : Grade P [] (dev (source n)) U k) : n ≤ k := by
  have v : Into [] [] id := ⟨valid (forget initial), by intro _ _ bad; cases bad⟩
  have eq : (dev (source n)).ren id = lam (K Y) (lam Y (chain g n)) := by
    rw [ren_as_sub]
    exact (sub_id _).trans (expose n)
  obtain ⟨_, _, _, _, a, va, ea⟩ := binder h v eq
  obtain ⟨_, _, _, _, b, vb, eb⟩ := binder a va ea
  exact countCalls b vb eb

end FrontierResearch.Growth
