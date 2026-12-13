import FrontierResearch.WrapGap
import FrontierResearch.BareResult
import FrontierResearch.Thin

namespace FrontierResearch.WrapTransfer
open Tm Root Regular Spines Alternating Interval FreshSpine Uniqueness BareResult
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {I : Bounds P}
  {T V X Y m f a d g b C B : Tm S} {i : Nat} {p q r o : S}
  {xs : List (Tm S)} {ρ : Nat → Nat}

abbrev Hi (I : Bounds P) := usePool I.hi
abbrev Lo (I : Bounds P) := usePool I.lo
abbrev push (xs : List (Tm S)) := xs.map (·.ren Nat.succ)
abbrev sh (m : Tm S) := m.ren Nat.succ

def out (T d : Tm S) := pi T (sh d)
def ret (o : S) (T : Tm S) := pi (sort o) (out (sh T) (var 0))
def call (i : Nat) (d b : Tm S) := app (app (var i) d) b
def branch (i : Nat) (d : Tm S) (xs : List (Tm S)) :=
  call (i+1) (sh d) (feed (var 0) (push xs))
def inner (i : Nat) (T d : Tm S) (xs : List (Tm S)) := lam T (branch i d xs)
def wrap (o : S) (i : Nat) (T : Tm S) (xs : List (Tm S)) :=
  lam (sort o) (inner (i+1) (sh T) (var 0) (push xs))

theorem up (h : R P Γ T (sort p)) : Future P Γ (T :: Γ) Nat.succ :=
  ⟨(valid h).extend h, fun d => .wk d (Subject.sound h), fun d => .wk d h⟩

theorem mapHi (k : Tight I) (g : Hi I Γ m T) (w : Future P Γ Δ ρ) :
    Hi I Δ (m.ren ρ) (T.ren ρ) := by
  obtain ⟨d, ⟨_, h⟩, f⟩ := k.exactly.2 g
  exact I.bound ⟨w.ordinary d, ⟨_, w.ordinary h⟩, f.move w⟩

theorem mapSpine (k : Tight I) (s : Spine P (Hi I) Γ T xs V) (w : Future P Γ Δ ρ) :
    Spine P (Hi I) Δ (T.ren ρ) (xs.map (·.ren ρ)) (V.ren ρ) := by
  induction s with
  | nil c => exact .nil (convRen c ρ)
  | cons c h d a _ ih =>
    rw [ren_inst] at ih
    exact .cons (convRen c ρ) (w.ordinary h) (w.ordinary d) (mapHi k a w) ih

theorem varHandles (h : R P Γ (var i) T) : Handles P Γ (var i) T := by
  intro _ r
  cases variableOnly r
  exact ⟨_, _, .refl, .refl, h⟩

theorem varLow (k : Tight I) (h : R P Γ (var i) T) (y : R P Γ T (sort p)) :
    Lo I Γ (var i) T := by
  refine k.exactly.1 ⟨Subject.sound h, ⟨_, Subject.sound y⟩, ?_⟩
  intro Δ ρ w
  exact fromEmpty w.valid k.exactly.2 (variableStuck _) (varHandles (w.only h))

private theorem weakenLow (k : Tight I) (h : Lo I Γ m X) (t : R P Γ T (sort p)) :
    Lo I (T :: Γ) (sh m) (sh X) := by
  obtain ⟨d, ⟨_, h⟩, f⟩ := I.pass h
  exact k.exactly.1 ⟨.wk d (Subject.sound t), ⟨_, .wk h (Subject.sound t)⟩, f.move (up t)⟩

theorem feedRen (m : Tm S) (xs : List (Tm S)) (ρ : Nat → Nat) :
    (feed m xs).ren ρ = feed (m.ren ρ) (xs.map (·.ren ρ)) := by
  induction xs generalizing m with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem feedSub (m : Tm S) (xs : List (Tm S)) (σ : Nat → Tm S) :
    (feed m xs).sub σ = feed (m.sub σ) (xs.map (·.sub σ)) := by
  induction xs generalizing m with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem branchPlug (i : Nat) (d f : Tm S) (xs : List (Tm S)) :
    (branch i d xs).inst f = call i d (feed f xs) := by
  change call i ((sh d).inst f) ((feed (var 0) (push xs)).inst f) = _
  rw [inst_ren_succ, inst, feedSub]
  have q (x : Tm S) : (x.ren Nat.succ).sub (single f) = x := inst_ren_succ _ _
  simp only [push, List.map_map, Function.comp_def, q]
  rw [show List.map (fun x => x) xs = xs from List.map_id xs]
  rfl

private theorem innerPlug (i : Nat) (T d : Tm S) (xs : List (Tm S)) :
    (inner (i+1) (sh T) (var 0) (push xs)).inst d = inner i T d xs := by
  have s (x : Tm S) : (sh (sh x)).sub (lift (single d)) = sh x := by
    rw [sub_ren_succ, ← inst, inst_ren_succ]
  unfold inner
  change lam ((sh T).inst d) ((branch (i+1) (var 0) (push xs)).sub (lift (single d))) = _
  rw [inst_ren_succ]
  unfold branch
  change lam T (call (i+1) (sh d) ((feed (var 0) (push (push xs))).sub (lift (single d)))) = _
  rw [feedSub]
  simp only [push, List.map_map, Function.comp_def, s]
  rfl

theorem outPlug (T d : Tm S) : (out (sh T) (var 0)).inst d = out T d := by
  change pi ((sh T).inst d) (sh d) = _
  rw [inst_ren_succ]; rfl

theorem retRen (o : S) (T : Tm S) (ρ : Nat → Nat) :
    (ret o T).ren ρ = ret o (T.ren ρ) := by
  simp only [ret, out, sh, ren, ren_ren]; rfl

theorem wrapRen (o : S) (i : Nat) (T : Tm S) (xs : List (Tm S)) (ρ : Nat → Nat) :
    (wrap o i T xs).ren ρ = wrap o (ρ i) (T.ren ρ) (xs.map (·.ren ρ)) := by
  simp only [wrap, inner, branch, call, push, sh, ren, ren_ren, feedRen,
    List.map_map, Function.comp_def]
  rfl

theorem run (o : S) (i : Nat) (T d f : Tm S) (xs : List (Tm S)) :
    Red (app (app (wrap o i T xs) d) f) (call i d (feed f xs)) := by
  refine .trans (.app .beta .refl) ?_
  rw [innerPlug, ← branchPlug]
  exact .beta

theorem retSort (v : R P Γ T (sort p)) (ax : P.ax o q)
    (u : P.rule p o o) (w : P.rule q o o) : R P Γ (ret o T) (sort o) := by
  have g := (valid v).sorts ax
  exact .prod g (.prod (.wk v g) (.wk (.start g) (.wk v g)) u) w

private theorem abstraction (t : R P Γ T (sort p)) (bT : Bare T) (rule : P.rule p q r)
    (z : Handles P (T :: Γ) b B) (y : Handles P (T :: Γ) B (sort q))
    (u : ∀ {f X}, Lo I Γ f X → Conv X T → Test P (Lo I) Γ (b.inst f) (B.inst f)) :
    Test P (Lo I) Γ (lam T b) (pi T B) := by
  intro args U s
  cases s with
  | nil c =>
    refine changeH ?_ c
    intro K h
    obtain ⟨_, _, rfl, l, e⟩ := fromLam h
    cases bT.fixed l
    obtain ⟨_, _, a, z1, j⟩ := z e
    obtain ⟨_, _, a1, w, h1⟩ := y z1
    cases w.fromSort
    exact ⟨_, _, .lam .refl a, .pi .refl (z1.trans a1),
        .abs (.reduce rfl j a1) (.prod t h1 rule)⟩
  | @cons _ f X Y _ _ _ c _ _ x p =>
    have a := piParts c
    have s := u x a.1.symm
    intro _ red
    exact expandH (s (p.change (convSub a.2 (single f)))) (feedRed .beta _) red

private theorem callHandles (h : R P Γ (var i) (ret o V))
    (s : Spine P (Hi I) Γ T xs V)
    (j : Lo I Γ d X) (c : Conv X (sort o)) (l : Lo I Γ f Y) (e : Conv Y T) :
    Stuck (call i d (feed f xs)) ∧ Handles P Γ (call i d (feed f xs)) d := by
  have v := valid h
  have a : Handles P Γ d (sort o) := changeH ((I.pass j).2.2.here v).empty c
  obtain ⟨st, b⟩ := neutralStep (variableStuck i) (varHandles h) a
  rw [outPlug] at b
  have u : Handles P Γ (feed f xs) V := (I.pass l).2.2.here v (s.change e)
  obtain ⟨r, t⟩ := neutralStep st b u
  rw [inst_ren_succ] at t
  exact ⟨r,t⟩

private theorem innerTest (k : Tight I) (t : R P Γ T (sort p)) (bT : Bare T)
    (u : P.rule p o o) (h : R P Γ (var i) (ret o V)) (s : Spine P (Hi I) Γ T xs V)
    (j : Lo I Γ d X) (c : Conv X (sort o)) :
    Test P (Lo I) Γ (inner i T d xs) (out T d) := by
  have w := weakenLow k j t
  have h' := (up t).only h
  rw [retRen] at h'
  have x := varLow k (.start t) (.wk t t)
  have r := convRen c Nat.succ
  refine abstraction t bT u (callHandles h' (mapSpine k s (up t)) w r x (.red .refl)).2
    (changeH ((I.pass w).2.2.here (valid h')).empty r) ?_
  intro f Y l e
  rw [branchPlug, inst_ren_succ]
  obtain ⟨x, y⟩ := callHandles h s j c l e
  intro args U p
  exact fromEmpty (valid h) k.exactly.2 x y (p.mono (fun a => I.sub a))

theorem wrapTest (k : Tight I) (t : R P Γ T (sort p)) (bT : Bare T)
    (ax : P.ax o q) (u : P.rule p o o) (w : P.rule q o o)
    (h : R P Γ (var i) (ret o V)) (s : Spine P (Hi I) Γ T xs V) :
    Test P (Lo I) Γ (wrap o i T xs) (ret o T) := by
  have g := (valid h).sorts ax
  have r := (up g).only h
  rw [retRen] at r
  have x := varLow k (.start g) (.wk g g)
  refine abstraction g .sort w
    (innerTest k (.wk t g) (bT.rename _) u r (mapSpine k s (up g)) x (.red .refl)).empty ?_ ?_
  · intro U z
    have b : Bare (out (sh T) (var 0)) := .prod (bT.rename _) .var
    cases b.fixed z
    exact ⟨_, _, .refl, .refl, .prod (.wk t g) (.wk (.start g) (.wk t g)) u⟩
  · intro d X j c
    rw [innerPlug, outPlug]
    exact innerTest k t bT u h s j c

private theorem typedFeed (h : D P Γ f T) (v : D P Γ V (sort r))
    (s : Spine P (Hi I) Γ T xs V) : D P Γ (feed f xs) V := by
  induction s generalizing f with
  | nil c => exact .conv rfl h v c
  | cons c y g _ _ ih => exact ih (.app (.conv rfl h y c) g) v

private theorem typedInner (k : Tight I) (t : R P Γ T (sort p)) (v : R P Γ V (sort r))
    (u : P.rule p o o) (h : R P Γ (var i) (ret o V)) (s : Spine P (Hi I) Γ T xs V)
    (y : R P Γ d (sort o)) : D P Γ (inner i T d xs) (out T d) := by
  have b := typedFeed (Subject.sound (.start t)) (Subject.sound (.wk v t)) (mapSpine k s (up t))
  have j := (up t).only h
  rw [retRen] at j
  have a := Has.app j (.wk y t)
  rw [outPlug] at a
  have c := Has.app (Subject.sound a) b
  rw [inst_ren_succ] at c
  exact .abs c (Subject.sound (.prod t (.wk y t) u))

theorem upper (k : Tight I) (t : R P Γ T (sort p)) (v : R P Γ V (sort r)) (bT : Bare T)
    (ax : P.ax o q) (u : P.rule p o o) (w : P.rule q o o)
    (h : R P Γ (var i) (ret o V)) (s : Spine P (Hi I) Γ T xs V) :
    Hi I Γ (wrap o i T xs) (ret o T) := by
  have g := (valid h).sorts ax
  have z := (up g).only h
  rw [retRen] at z
  have d := typedInner k (.wk t g) (.wk v g) u z (mapSpine k s (up g)) (.start g)
  have y := Subject.sound (retSort t ax u w)
  refine I.bound ⟨.abs d y, ⟨_,y⟩, ?_⟩
  intro Δ ρ j
  change Test P (Lo I) Δ ((wrap o i T xs).ren ρ) ((ret o T).ren ρ)
  rw [wrapRen, retRen]
  have e := j.only h
  rw [retRen] at e
  exact wrapTest k (j.only t) (bT.rename _) ax u w e (mapSpine k s j)

/-- The application headed by the fresh variable cannot contract at
    the root. Its assigned domain can only reduce from V. -/
theorem reflectCall (l : Lookup Γ i (ret o V)) (g : Handles P Γ (call i d m) X) :
    Handles P Γ m V := by
  intro a r
  obtain ⟨_, _, u, _, j⟩ := g (.app .refl r)
  have b : ∀ {f}, Red (app (var i) d) f → ∃ y, f = app (var i) y := by
    intro f h
    obtain ⟨_, _, q, _, e⟩ := fromApp h
    cases variableOnly q
    rcases e with w | ⟨_, _, t, _⟩
    · exact ⟨_, w⟩
    · cases t
  obtain ⟨_, _, p, q, e⟩ := fromApp u
  obtain ⟨_, rfl⟩ := b p
  rcases e with eq | ⟨_,_,c,_⟩
  · subst eq
    obtain ⟨_, _, t, d1, _⟩ := Pair.appInv j
    obtain ⟨_, _, z, _, x⟩ := Pair.appInv t
    obtain ⟨_, _, eq, _, b1⟩ := (Pair.varInv z l).pi_inv
    cases eq
    have y := (b1.sub (single _)).trans x
    rw [← inst, outPlug] at y
    obtain ⟨_, _, eq, n, _⟩ := y.pi_inv
    cases eq
    exact ⟨_, _, q, n, d1⟩
  · cases c

private theorem lowerHandles (k : Tight I) (l : Lookup Γ i (ret o V)) (x : R P Γ d (sort o))
    (q : Hi I Γ d (sort o)) (t : Hi I Γ m T) (r : R P Γ T (sort p))
    (u : P.rule p o o) (w : D P Γ (ret o T) (sort o))
    (g : Lo I Γ (wrap o i T xs) (ret o T)) : Handles P Γ (feed m xs) V := by
  have s := (I.pass g).2.2.here (valid x)
  have a : D P Γ (out T d) (sort o) := Subject.sound (.prod r (.wk x r) u)
  have y : Spine P (Hi I) Γ (out T d) [m] d :=
    .cons (.red .refl) a (k.exactly.2 t).1 t (.nil (.red (by rw [inst_ren_succ]; exact .refl)))
  have b := outPlug T d
  have j : Spine P (Hi I) Γ (ret o T) [d,m] d :=
    .cons (.red .refl) w (Subject.sound x) q (by rw [b]; exact y)
  intro _ red
  exact reflectCall l (GapTerm.stable (s j) (run _ _ _ _ _ _)) red

private theorem unshift (v : Valid P .only Γ) (a : Handles P (T :: Γ) (sh m) (sh V)) :
    Handles P Γ m V := by
  intro _ r
  obtain ⟨_, _, w, k, g⟩ := a (r.ren Nat.succ)
  have q := Thin.drop v g w
  have p := w.ren Nat.pred
  have z := k.ren Nat.pred
  rw [Thin.lower] at z p
  exact ⟨_, _, p, z, q⟩

/-- A failed upper list at a bare assigned type can be detected
    by a test that has just one independent functional parameter. -/
theorem detect (k : Tight I) (t : R P Γ T (sort p)) (v : R P Γ V (sort r))
    (bT : Bare T) (ax : P.ax o q) (u : P.rule p o o) (z : P.rule r o o) (w : P.rule q o o)
    (g : Hi I Γ m T) (s : Spine P (Hi I) Γ T xs V) (bad : ¬ Handles P Γ (feed m xs) V) :
    Gap I ⟨ret o V :: Γ, wrap o 0 (sh T) (push xs), ret o (sh T)⟩ := by
  have h := retSort v ax z w
  have f := Has.start h
  rw [retRen] at f
  have y := mapSpine k s (up h)
  have b := upper k (.wk t h) (.wk v h) (bT.rename _) ax u w f y
  refine ⟨b, ?_⟩
  intro low
  have o1 := (valid f).sorts ax
  have y1 := I.sub (varLow k (.start o1) (.wk o1 o1))
  have a := weakenLow k low o1
  unfold sh at a
  rw [wrapRen, retRen] at a
  have t2 := Has.wk (Has.wk t h) o1
  have look : Lookup (sort o :: ret o V :: Γ) 1 (ret o (sh (sh V))) := by
    rw [← retRen, ← retRen]
    exact .succ .zero
  have x := mapHi k (mapHi k g (up h)) (up o1)
  have e : Handles P (sort o :: ret o V :: Γ) (feed (sh (sh m)) (push (push xs))) (sh (sh V)) :=
    lowerHandles k look (.start o1) y1 x t2 u (Subject.sound (retSort t2 ax u w)) a
  apply bad
  have j : Handles P (sort o :: ret o V :: Γ) (sh (sh (feed m xs))) (sh (sh V)) := by
    simp only [sh, feedRen]
    intro _ red
    exact e red
  intro _ red
  exact unshift (valid t) (unshift (valid f) j) red

end FrontierResearch.WrapTransfer
