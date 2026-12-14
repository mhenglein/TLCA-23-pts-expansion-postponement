import FrontierResearch.DomainDescentEdge

namespace FrontierResearch.ReturnSite
open Tm Regular
open ContextStep (sh underOne)
open HeadCall (CanType Recover)
open NormalTelescope (Rules)
open ResidualCall (Source Site From Fits Answer Block)
open DomainDescent (Switch Edge)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q s : S}
  {A B T U V L a b c m n z : Tm S}

/-- The three-slot source.  The list is newest-first: K, z, X. -/
def fixed (e : S) : Source S :=
  ⟨[pi (var 1) (sort e), var 0, sort e],
    var 2, app (var 1) (var 0), var 1⟩

private def root (e : S) : Source S :=
  ⟨[], (fixed e).ann, (fixed e).body, (fixed e).arg⟩

private def selfMap (e : S) : Nat → Tm S := fun i =>
  match i with
  | 0 => lam (pi ((fixed e).term) (sort e)) (sort e)
  | 1 => lam (app (var 0) (var 1)) (sort e)
  | 2 => pi ((fixed e).term) (sort e)
  | _ => var i

private def sourceDomain (e : S) : Tm S := pi ((fixed e).term) (sort e)

private def actual (e : S) : Tm S := lam (app (var 0) (var 1)) (sort e)

private theorem rootOver (e : S) : (root e).over (fixed e).ctx = fixed e := by
  rfl

private theorem fixedTermRed (e : S) :
    Red ((fixed e).term) (app (var 0) (var 1)) := by
  exact .beta

private theorem selfR (r : Rules P e) :
    R P (fixed e).ctx (sourceDomain e) (sort e) ∧
      R P (fixed e).ctx (actual e) (pi (app (var 0) (var 1)) (sort e)) ∧
      Red (sourceDomain e) (pi (app (var 0) (var 1)) (sort e)) := by
  have rx : R P [] (sort e) (sort e) := .ax r.ax
  have s1 : R P [sort e] (sort e) (sort e) := .wk rx rx
  have z1 : R P [sort e] (var 0) (sort e) := .start rx
  have s2 : R P [var 0, sort e] (sort e) (sort e) := .wk s1 z1
  have z2 : R P [var 0, sort e] (var 0) (var 1) := .start z1
  have x2 : R P [var 0, sort e] (var 1) (sort e) := .wk z1 z1
  have s3 : R P [var 1, var 0, sort e] (sort e) (sort e) := .wk s2 x2
  have kt : R P [var 0, sort e] (pi (var 1) (sort e)) (sort e) :=
    .prod x2 s3 (r.rule e)
  have vf : Valid P .only (fixed e).ctx := (valid kt).extend kt
  have k3 : R P (fixed e).ctx (var 0) (pi (var 2) (sort e)) := .start kt
  have z3 : R P (fixed e).ctx (var 1) (var 2) := .wk z2 kt
  have x3 : R P (fixed e).ctx (var 2) (sort e) := .wk x2 kt
  have sx : R P (var 2 :: (fixed e).ctx) (sort e) (sort e) :=
    .wk (vf.sorts r.ax) x3
  have hb : R P (var 2 :: (fixed e).ctx) (app (var 1) (var 0)) (sort e) :=
    .app (.wk k3 x3) (.start x3)
  have hl : R P (fixed e).ctx (lam (var 2) (app (var 1) (var 0)))
      (pi (var 2) (sort e)) :=
    .abs hb (.prod x3 sx (r.rule e))
  have ht : R P (fixed e).ctx (fixed e).term (sort e) := .app hl z3
  have a0 : R P (fixed e).ctx (sourceDomain e) (sort e) :=
    .prod ht (.wk (vf.sorts r.ax) ht) (r.rule e)
  have kz : R P (fixed e).ctx (app (var 0) (var 1)) (sort e) := .app k3 z3
  have sz : R P (app (var 0) (var 1) :: (fixed e).ctx) (sort e) (sort e) :=
    .wk (vf.sorts r.ax) kz
  have ar : R P (fixed e).ctx (actual e)
      (pi (app (var 0) (var 1)) (sort e)) :=
    .abs sz (.prod kz sz (r.rule e))
  exact ⟨a0, ar, by
    unfold sourceDomain
    exact .pi (fixedTermRed e) .refl⟩

private theorem selfMapTo (r : Rules P e) :
    MapTo P .ordinary (fixed e).ctx (fixed e).ctx (selfMap e) := by
  have hx : D P [] (sort e) (sort e) := .ax r.ax
  have s1 : D P [sort e] (sort e) (sort e) := .wk hx hx
  have z1 : D P [sort e] (var 0) (sort e) := .start hx
  have s2 : D P [var 0, sort e] (sort e) (sort e) := .wk s1 z1
  have z2 : D P [var 0, sort e] (var 0) (var 1) := .start z1
  have x2 : D P [var 0, sort e] (var 1) (sort e) := .wk z1 z1
  have s3 : D P [var 1, var 0, sort e] (sort e) (sort e) := .wk s2 x2
  have kt : D P [var 0, sort e] (pi (var 1) (sort e)) (sort e) :=
    .prod x2 s3 (r.rule e)
  have vf : Valid P .ordinary (fixed e).ctx := (valid kt).extend kt
  have k3 : D P (fixed e).ctx (var 0) (pi (var 2) (sort e)) := .start kt
  have z3 : D P (fixed e).ctx (var 1) (var 2) := .wk z2 kt
  have x3 : D P (fixed e).ctx (var 2) (sort e) := .wk x2 kt
  have sx : D P (var 2 :: (fixed e).ctx) (sort e) (sort e) :=
    .wk (vf.sorts r.ax) x3
  have hb : D P (var 2 :: (fixed e).ctx) (app (var 1) (var 0)) (sort e) :=
    .app (.wk k3 x3) (.start x3)
  have hl : D P (fixed e).ctx (lam (var 2) (app (var 1) (var 0)))
      (pi (var 2) (sort e)) :=
    .abs hb (.prod x3 sx (r.rule e))
  have ht : D P (fixed e).ctx (fixed e).term (sort e) := .app hl z3
  have a0 : D P (fixed e).ctx (pi (fixed e).term (sort e)) (sort e) :=
    .prod ht (.wk (vf.sorts r.ax) ht) (r.rule e)
  have sk : D P (pi (fixed e).term (sort e) :: (fixed e).ctx)
      (sort e) (sort e) := .wk (vf.sorts r.ax) a0
  have i0 : D P (fixed e).ctx
      (lam (pi (fixed e).term (sort e)) (sort e))
      (pi (pi (fixed e).term (sort e)) (sort e)) :=
    .abs sk (.prod a0 sk (r.rule e))
  have kz : D P (fixed e).ctx (app (var 0) (var 1)) (sort e) := .app k3 z3
  have sz : D P (app (var 0) (var 1) :: (fixed e).ctx) (sort e) (sort e) :=
    .wk (vf.sorts r.ax) kz
  have i1raw : D P (fixed e).ctx
      (lam (app (var 0) (var 1)) (sort e))
      (pi (app (var 0) (var 1)) (sort e)) :=
    .abs sz (.prod kz sz (r.rule e))
  have i1 : D P (fixed e).ctx
      (lam (app (var 0) (var 1)) (sort e))
      (pi (fixed e).term (sort e)) :=
    .conv rfl i1raw a0 (.symm (.red (.pi (fixedTermRed e) .refl)))
  refine ⟨vf, ?_⟩
  intro i A h
  cases h with
  | zero =>
    change D P (fixed e).ctx
      (lam (pi (fixed e).term (sort e)) (sort e))
      (pi (pi (fixed e).term (sort e)) (sort e))
    exact i0
  | succ h =>
    cases h with
    | zero =>
      change D P (fixed e).ctx
        (lam (app (var 0) (var 1)) (sort e))
        (pi (fixed e).term (sort e))
      exact i1
    | succ h =>
      cases h with
      | zero =>
        change D P (fixed e).ctx
          (pi (fixed e).term (sort e)) (sort e)
        exact a0
      | succ h => cases h

private theorem selfD (r : Rules P e) :
    D P (fixed e).ctx (sourceDomain e) (sort e) ∧
      D P (fixed e).ctx (actual e) (sourceDomain e) := by
  have q := selfMapTo r
  have lx : Lookup (fixed e).ctx 2 (sort e) := by
    change Lookup [pi (var 1) (sort e), var 0, sort e] 2 (sort e)
    exact .succ (.succ .zero)
  have lz : Lookup (fixed e).ctx 1 (var 2) := by
    change Lookup [pi (var 1) (sort e), var 0, sort e] 1 (var 2)
    exact .succ .zero
  have dx := q.vars lx
  have dz := q.vars lz
  change D P (fixed e).ctx (sourceDomain e) (sort e) at dx
  change D P (fixed e).ctx (actual e) (sourceDomain e) at dz
  exact ⟨dx, dz⟩

private def probeMap (X z K : Tm S) : Nat → Tm S := fun i =>
  match i with
  | 0 => K
  | 1 => z
  | 2 => X
  | _ => var i

private theorem probeMapTo (x : D P Γ X (sort e)) (z0 : D P Γ z X)
    (k : D P Γ K (pi X (sort e))) :
    MapTo P .ordinary (fixed e).ctx Γ (probeMap X z K) := by
  refine ⟨valid x, ?_⟩
  intro i A h
  cases h with
  | zero =>
    change D P Γ K (pi X (sort e))
    exact k
  | succ h =>
    cases h with
    | zero =>
      change D P Γ z X
      exact z0
    | succ h =>
      cases h with
      | zero =>
        change D P Γ X (sort e)
        exact x
      | succ h => cases h

private theorem actualSub (X z K : Tm S) :
    (actual e).sub (probeMap X z K) = lam (app K z) (sort e) := by
  unfold actual probeMap
  simp only [sub]

private theorem fixedTermSub (X z K : Tm S) :
    (fixed e).term.sub (probeMap X z K) =
      app (lam X (app (K.ren Nat.succ) (var 0))) z := by
  unfold fixed Source.term probeMap
  simp [sub, lift]

private theorem domainSub (X z K : Tm S) :
    (sourceDomain e).sub (probeMap X z K) =
      pi ((fixed e).term.sub (probeMap X z K)) (sort e) := by
  unfold sourceDomain
  simp only [sub]

private theorem noAnswer (r : Rules P e) (x : D P Γ X (sort e)) (z0 : D P Γ z X)
    (k : D P Γ K (pi X (sort e)))
    (J : Tm S) (j : Red (app (lam X (app (K.ren Nat.succ) (var 0))) z) J)
    (sj : R P Γ J (sort e))
    (bad : ¬ Recover P Γ (app K z)) :
    ¬ Answer P (fixed e).ctx (actual e) (sourceDomain e) := by
  intro h
  obtain ⟨U, f, y⟩ := h
  have q := probeMapTo (e := e) x z0 k
  have left : Red ((fixed e).term.sub (probeMap X z K)) J := by
    rw [fixedTermSub]
    exact j
  have sortedJ : R P Γ (pi J (sort e)) (sort e) :=
    .prod sj (((valid sj).extend sj).sorts r.ax) (r.rule e)
  obtain ⟨W, redU, sortedW, _⟩ :=
    (f.move q).cut (.pi left .refl) |>.test sortedJ
  obtain ⟨E, t, redYU, _, _⟩ := Repair.generation y
  have redSub := redYU.sub (probeMap X z K)
  change Red (pi (app K z) (E.sub (lift (probeMap X z K)))) (U.sub (probeMap X z K)) at redSub
  obtain ⟨C, D, eq, redDom, _⟩ := redSub.trans redU |>.pi_inv
  rw [eq] at sortedW
  obtain ⟨s, d⟩ := Regular.domain sortedW
  exact bad ⟨C, redDom, ⟨_, d⟩⟩

theorem edge (r : Rules P e)
    (test : ∃ (Γ : List (Tm S)) (X z K : Tm S),
      D P Γ X (sort e) ∧ D P Γ z X ∧ D P Γ K (pi X (sort e)) ∧
      (∃ J, Red (app (lam X (app (K.ren Nat.succ) (var 0))) z) J ∧
        R P Γ J (sort e)) ∧
      ¬ Recover P Γ (app K z)) :
    Edge P (fixed e) (fixed e) := by
  obtain ⟨Γ, X, z, K, x, z0, k, testJ, bad⟩ := test
  obtain ⟨J, j, sj⟩ := testJ
  have no := noAnswer r x z0 k J j sj bad
  have sr := selfR r
  have sd := selfD r
  have fromH : From P (fixed e) (fixed e).ctx (sourceDomain e)
      ((fixed e).body.sub (lift (selfMap e))) (actual e) := by
    refine ⟨selfMap e, selfMapTo r, ?_, .refl, .refl⟩
    change Red (sourceDomain e) (sourceDomain e)
    exact .refl
  have site : Site (root e) (sourceDomain e)
      (pi (app (var 0) (var 1)) (sort e)) := by
    exact .dom .root
  have mark := site.mark sd.1
  have block : Block P (fixed e).ctx (sourceDomain e)
      (pi (app (var 0) (var 1)) (sort e)) :=
    ResidualCall.cannotAgree no sr.2.1 (.red sr.2.2)
  have miss := DomainDescent.miss block .refl mark sd.1 sd.2
  have sw : Switch P (fixed e).ctx (sourceDomain e)
      (pi (app (var 0) (var 1)) (sort e)) (actual e) (root e) := by
    refine ⟨sourceDomain e, pi (app (var 0) (var 1)) (sort e), e,
      .refl, site, .refl, sd.1, sd.2, no,
      ⟨_, .same, sr.2.1⟩, block, miss, miss.failure⟩
  refine ⟨(fixed e).ctx, sourceDomain e,
    (fixed e).body.sub (lift (selfMap e)), actual e,
    pi (app (var 0) (var 1)) (sort e), root e, fromH, ⟨e, sr.1⟩,
    sr.2.1, sr.2.2, no, sw, ?_⟩
  exact (rootOver e).symm

end FrontierResearch.ReturnSite
