import FrontierResearch.UpperCallEnv

namespace FrontierResearch.UpperCall
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Plus)
open Spines (expandH changeH feedRed)
open Alternating (openLow included)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q s t : S}
  {A B L X T U V W : Tm S} {a b c d f h m n r : Tm S} {args : List (Tm S)} {σ : Nat → Tm S}
  {i j k l : Nat}

theorem product {u : S} (d : D P Γ A (sort s))
    (ga : Good P Γ A (sort s)) (gb : Good P (A :: Γ) B (sort t)) (rule : P.rule s t u) :
    Good P Γ (pi A B) (sort u) := by
  intro Δ σ e
  apply sortTest
  intro U r
  obtain ⟨_, _, rfl, ra, rb⟩ := Red.pi_inv (A := A.sub σ) (B := B.sub (lift σ)) r
  obtain ⟨_, p, ha⟩ := atSort ga e ra
  obtain ⟨_, q, hb⟩ := atSort gb (e.up d (ra.trans p) ha) rb
  exact ⟨_, _, .pi p q, .refl, .prod ha hb rule⟩

/-- A nonempty spine makes the body induction available at an actual
    substitution. For the empty spine keep the two product inductions. -/
theorem abstraction {u : S} (d : D P Γ A (sort s))
    (ga : Good P Γ A (sort s)) (gB : Good P (A :: Γ) B (sort t))
    (rule : P.rule s t u) (gb : Good P (A :: Γ) b B) :
    Good P Γ (lam A b) (pi A B) := by
  intro Δ σ e args U path
  cases path with
  | nil c =>
    refine changeH ?_ c
    intro W r
    obtain ⟨_, _, rfl, ra, rb⟩ := Root.fromLam (A := A.sub σ) (b := b.sub (lift σ)) r
    obtain ⟨_, p, ha⟩ := atSort ga e ra
    have ex := e.up d (ra.trans p) ha
    obtain ⟨_, _, q, bw, hb⟩ := (gb ex).empty rb
    obtain ⟨_, wz, hz⟩ := atSort gB ex bw
    exact ⟨_, _, .lam p q, .pi (ra.trans p) (bw.trans wz),
      .abs (.reduce rfl hb wz) (.prod ha hz rule)⟩
  | cons c _ da ka tail =>
    obtain ⟨dx, dy⟩ := components (A := A.sub σ) (B := B.sub (lift σ)) c
    have ha : D P Δ _ (A.sub σ) := .conv rfl da (transport d e.map) dx.symm
    have body := gb (e.plugging ha (((openLow P ka).2.2).change dx.symm))
    rw [plugSub, plugSub] at body
    intro u r
    exact expandH (body (tail.change (convSub dy (single _)))) (feedRed .beta _) r

theorem fundamental (j : Front P) (h : Plus P Γ m T) : Good P Γ m T := by
  induction h with
  | ax ax =>
    intro Δ σ e
    apply sortTest
    intro U r
    cases r.fromSort
    exact ⟨_, _, .refl, .refl, e.ok.sorts ax⟩
  | start =>
    intro Δ σ e args V q
    exact ((e.vars .zero).2.here e.ok) (q.mono (fun h => included P h))
  | wk _ _ i _ =>
    intro Δ σ e
    rw [sh, sh, sub_ren, sub_ren]
    exact i e.tail
  | prod d _ rule i k => exact product d.forget i k rule
  | abs d _ rule _ i k l => exact abstraction d.forget i k rule l
  | app d b rule f a i k l n =>
    intro Δ σ e
    rw [sub_inst]
    exact j e.ok
      ⟨transport f.forget e.map, ⟨_, transport (.prod d.forget b.forget rule) e.map⟩, l.safe e⟩
      ((product d.forget i k rule).safe e)
      ⟨transport a.forget e.map, ⟨_, transport d.forget e.map⟩, n.safe e⟩
  | conv _ _ c i _ =>
    intro Δ σ e
    exact (i e).change (convSub c _)

theorem frontEP (j : Front P) : EP P := by
  apply (Functions.criterion P).mpr
  intro Γ L b B X c s U hb _ hd r
  have d := instantiate hb hd
  have e : Env P Γ Γ var := by
    refine ⟨valid d, ?_⟩
    intro i A k
    rw [sub_id]
    exact ⟨Subject.sound ((valid d).vars k), variableSafe ((valid d).vars k)⟩
  have h := fundamental j (NormalTelescope.enrich (Subject.sound d)) e
  rw [sub_id, sub_id] at h
  exact h.empty r

end FrontierResearch.UpperCall
