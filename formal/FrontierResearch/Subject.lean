import FrontierResearch.Application

namespace FrontierResearch.Subject
open Tm Regular Application
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {m a b A B X Y T : Tm S} {s t : S}

private theorem pull (m : Tm S) (ρ : Nat → Nat) (h : Par (m.ren ρ) b) :
    ∃ u, Par m u ∧ b = u.ren ρ := by
  induction m generalizing ρ b with
  | var => cases h; exact ⟨_, .var, rfl⟩
  | sort => cases h; exact ⟨_, .sort, rfl⟩
  | lam _ _ i j =>
    cases h with
    | lam r q =>
      obtain ⟨_, p, rfl⟩ := i _ r
      obtain ⟨_, k, rfl⟩ := j _ q
      exact ⟨_, .lam p k, rfl⟩
  | pi _ _ i j =>
    cases h with
    | pi r q =>
      obtain ⟨_, p, rfl⟩ := i _ r
      obtain ⟨_, k, rfl⟩ := j _ q
      exact ⟨_, .pi p k, rfl⟩
  | app f a i j =>
    change Par (app (f.ren ρ) (a.ren ρ)) b at h
    generalize e : f.ren ρ = g at h
    cases h with
    | app r q =>
      subst g
      obtain ⟨_, p, rfl⟩ := i _ r
      obtain ⟨_, k, rfl⟩ := j _ q
      exact ⟨_, .app p k, rfl⟩
    | beta r q =>
      obtain ⟨_, k, rfl⟩ := j _ q
      cases f with
      | lam A body =>
        change lam _ _ = _ at e
        cases e
        obtain ⟨_, l, h⟩ := i ρ (.lam (.id _) r)
        cases l with
        | lam _ rb =>
          injection h with _ eb
          rw [eb]
          exact ⟨_, .beta rb k, (ren_inst _ _ _).symm⟩
      | _ => cases e

private theorem changeCtx (h : D P (A :: Γ) m T) (ha : D P Γ A (sort s))
    (hx : D P Γ X (sort t)) (q : Red A X) : D P (X :: Γ) m T := by
  have v : MapTo P .ordinary (A :: Γ) (X :: Γ) var := by
    refine ⟨(valid hx).extend hx, ?_⟩
    intro i U l
    rw [sub_id]
    cases l with
    | zero => exact .conv rfl (.start hx) (.wk ha hx) (.symm (.red (q.ren _)))
    | succ g => exact .wk ((valid hx).vars g) hx
  simpa only [sub_id] using transport h v

private theorem lambda (h : D P Γ (lam A b) T) :
    ∃ E u, Conv (pi A E) T ∧ D P (A :: Γ) b E ∧ D P Γ (pi A E) (sort u) := by
  generalize e : lam A b = m at h
  induction h generalizing A b with
  | abs hb hp => cases e; exact ⟨_, _, .red .refl, hb, hp⟩
  | conv _ _ _ c ih _ =>
    obtain ⟨_, _, r, g, k⟩ := ih e
    exact ⟨_, _, .trans r c, g, k⟩
  | @wk _ m _ _ _ _ hx ih _ =>
    cases m with
    | lam A' b' =>
      change lam A b = lam _ _ at e
      cases e
      obtain ⟨E, u, r, g, k⟩ := ih rfl
      obtain ⟨_, p, q⟩ := r.join
      exact ⟨_, u, .trans (.red (p.ren _)) (.symm (.red (q.ren _))), below g hx, .wk k hx⟩
    | _ => cases e
  | reduce bad => cases bad
  | _ => cases e

private theorem resultSort (hf : D P Γ m (pi X Y)) (ha : D P Γ a X) :
    ∃ s, D P Γ (Y.inst a) (sort s) := by
  rcases regular hf with ⟨_, bad⟩ | ⟨_, hp⟩
  · cases bad
  obtain ⟨_, h⟩ := codomain hp
  exact ⟨_, instantiate h ha⟩

private theorem contract (hf : D P Γ (lam A b) (pi X Y)) (ha : D P Γ a X) :
    D P Γ (b.inst a) (Y.inst a) := by
  obtain ⟨E, _, c, hb, hp⟩ := lambda hf
  obtain ⟨_, p, q⟩ := c.join
  obtain ⟨_, _, rfl, da, de⟩ := p.pi_inv
  obtain ⟨_, _, e, dx, dy⟩ := q.pi_inv
  cases e
  obtain ⟨_, hA⟩ := domain hp
  have h : D P Γ a A := .conv rfl ha hA (.trans (.red dx) (.symm (.red da)))
  obtain ⟨_, hy⟩ := resultSort hf ha
  exact .conv rfl (instantiate hb h) hy (convSub (.trans (.red de) (.symm (.red dy))) (single a))

theorem parallel (h : D P Γ m T) (p : Par m b) : D P Γ b T := by
  induction h generalizing b with
  | ax a => cases p; exact .ax a
  | start g => cases p; exact .start g
  | wk _ hx i _ =>
    obtain ⟨_, g, rfl⟩ := pull _ _ p
    exact .wk (i g) hx
  | prod ha _ rule i j =>
    cases p with
    | pi r q => exact .prod (i r) (changeCtx (j q) ha (i r) r.red) rule
  | abs _ hp i j =>
    cases p with
    | lam r q =>
      have hk := j (.pi r (.id _))
      obtain ⟨_, hA⟩ := domain hp
      obtain ⟨_, hX⟩ := domain hk
      exact .conv rfl (.abs (changeCtx (i q) hA hX r.red) hk) hp
        (.symm (.red (.pi r.red .refl)))
  | @app Γ f a X Y hf ha i j =>
    obtain ⟨_, hy⟩ := resultSort hf ha
    cases p with
    | app r q =>
      exact .conv rfl (.app (i r) (j q)) hy (.symm (.red ((Par.id Y).inst q).red))
    | beta r q =>
      exact .conv rfl (contract (i (.lam (.id _) r)) (j q)) hy
        (.symm (.red ((Par.id Y).inst q).red))
  | conv e _ g c i _ => exact .conv e (i p) g c
  | reduce bad => cases bad

theorem reduction (h : D P Γ m T) (r : Red m b) : D P Γ b T :=
  r.preserve (Q := fun x => D P Γ x T) (fun d p => parallel d p) h

theorem sound (h : R P Γ m T) : D P Γ m T := by
  induction h with
  | ax a => exact .ax a
  | start _ i => exact .start i
  | wk _ _ i j => exact .wk i j
  | prod _ _ r i j => exact .prod i j r
  | abs _ _ i j => exact .abs i j
  | app _ _ i j => exact .app i j
  | conv bad => cases bad
  | reduce _ _ r i =>
    rcases regular i with ⟨_, rfl⟩ | ⟨_, hp⟩
    · rwa [r.fromSort]
    · exact .conv rfl i (reduction hp r) (.red r)

theorem narrow (n : Narrow P Γ Δ) (h : D P Γ m T) : D P Δ m T := by
  have w : MapTo P .ordinary Γ Δ var := by
    induction n generalizing m T with
    | same =>
      refine ⟨valid h, ?_⟩
      intro i A l; rw [sub_id]; exact (valid h).vars l
    | @cons Ξ Ψ X Y t n r hy ih =>
      have hx : ∃ u, D P Ξ X (sort u) := by
        generalize e : X :: Ξ = Ω at h
        induction h with
        | ax => cases e
        | start h | wk _ h => cases e; exact ⟨_, h⟩
        | prod _ _ _ i _ | app _ _ i _ | conv _ _ _ _ i _ => exact i e
        | abs _ _ _ j => exact j e
        | reduce bad => cases bad
      obtain ⟨u, hx⟩ := hx
      have env := ih hx
      have k : D P Ψ X (sort u) := by simpa only [sub_id] using transport hx env
      have y := sound hy
      refine ⟨(valid y).extend y, ?_⟩
      intro i U l
      rw [sub_id]
      cases l with
      | zero => exact .conv rfl (.start y) (.wk k y) (.symm (.red (r.ren _)))
      | succ g =>
        have hg := env.vars g
        rw [sub_id] at hg
        exact .wk hg y
  simpa only [sub_id] using transport h w

theorem necessary (ep : EP P) : Apps P := by
  intro Γ Δ f a s U n h r
  have d := reduction (narrow n (sound h)) r
  exact ⟨U, .refl, Repair.exactSort (Repair.drop (ep _ _ _ d))⟩

theorem criterion : EP P ↔ Apps P := ⟨necessary, Application.sufficient⟩

/-- A bad application requires a whole cone of failures at the same sort
    in the specified target context. No normal form is presumed. -/
def BadApp (P : Spec S) :=
  ∃ Γ Δ f a s U, Narrow P Γ Δ ∧ R P Γ (app f a) (sort s) ∧ Red (app f a) U ∧
    ∀ V, Red U V → ¬ R P Δ V (sort s)

theorem failure : ¬ EP P ↔ BadApp P := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro none
    apply bad
    apply Application.sufficient
    intro Γ Δ f a s U n h r
    apply Classical.byContradiction
    intro miss
    exact none ⟨Γ, Δ, f, a, s, U, n, h, r, fun V q g => miss ⟨V, q, g⟩⟩
  · rintro ⟨Γ, Δ, f, a, s, U, n, h, r, block⟩ ep
    obtain ⟨V, q, g⟩ := necessary ep Γ Δ f a s U n h r
    exact block V q g

end FrontierResearch.Subject
