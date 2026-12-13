import FrontierResearch.Feedback

/-! Postponement at the proposed recursive call reduces to postponement
    at two proper subterms. No fixed point or global EP is assumed. -/
namespace FrontierResearch.FeedbackTest
open Tm Regular Descent FrontierResearch.Stream TypeEquation Retraction Feedback
open Uniqueness
open Delay (P star)
variable {k : Mode} {Γ : List Term} {H F X V T Y : Term}

private theorem functional : Functional P :=
  ⟨fun {_ _ _} _ _ => rfl, fun {_ _ _ _} _ _ => rfl⟩

private theorem ordinary (d : Has P k Γ X T) : D P Γ X T := by
  cases k with
  | ordinary => exact d
  | only => exact Subject.sound d

private theorem resultIsStar (f : D P [] F Endo) (g : D P Γ (app F X) T) : Conv T star := by
  cases view g with
  | app h _ p =>
    have c := unique functional h (inContext f (valid g) (closedStar.prod closedStar))
    exact p.symm.trans (convSub (piParts c).2 (single X))

/-- The body F (...) pins down the final result of all three products. -/
theorem typeOfStep (f : D P [] F Endo) (h : D P [] (step H F) T) :
    Conv T (form H star) := by
  cases view h with
  | abs a _ p =>
    cases view a with
    | abs b _ q =>
      cases view b with
      | abs g _ r =>
        exact p.symm.trans (piCod star (q.symm.trans
          (piCod (var 0) (r.symm.trans (piCod (param H) (resultIsStar f g))))))

/-- The first call to d takes H itself as its type argument. The
    next argument is d, so its assigned type must be convertible to H. -/
theorem equation (f : D P [] F Endo) (h : D P [] (point H F) T) :
    Conv H (form H star) := by
  cases view h with
  | app ha _ _ =>
    cases view ha with
    | app hb d _ =>
      cases view hb with
      | app hc _ c =>
        have e := (piParts (typeOfStep f hc)).2
        have w := c.symm.trans (convSub e (single H))
        exact (piParts w).1.symm.trans (typeOfStep f d)

theorem parameter (h : Has P k [] (point H F) T) : Has P k [] H star := by
  cases k with
  | ordinary =>
    cases view h with
    | app _ a _ =>
      cases view a with
      | abs _ p _ => obtain ⟨_, v⟩ := domain p; exact v
  | only =>
    obtain ⟨_, _, _, a, _⟩ := Pair.appInv h
    obtain ⟨_, _, _, _, p⟩ := Repair.generation a
    obtain ⟨_, v⟩ := domain p
    exact v

theorem necessary (f : D P [] F Endo) (h : Has P k [] (point H F) T) : Solves k H star :=
  ⟨parameter h, equation f (ordinary h)⟩

/-- Any result at all already forces the equation. In the forward
    construction one gets the exact result ★. -/
theorem test (f : Has P k [] F Endo) :
    (∃ T, Has P k [] (point H F) T) ↔ Solves k H star := by
  constructor
  · rintro ⟨_, d⟩
    exact necessary (ordinary f) d
  · exact fun h => ⟨_, pointType h f⟩

/-- R substitution under the three binders needs an actual inhabitant
    at H. The derived operator creates it at exactly H. -/
theorem inhabit (e : Equation k) (h : Has P k [] H star) :
    ∃ x, Has P k [] x H := by
  obtain ⟨z, d, _⟩ := uniform e
  have p := closed h
  have g := Has.app d h
  have eq : (pi endAt (var 1)).inst H = pi (pi H H) (H.ren Nat.succ) := by
    simp only [endAt, inst, sub, lift, single, p.renames]
  change Has P k [] (app z H) ((pi endAt (var 1)).inst H) at g
  rw [eq, p.renames] at g
  exact ⟨_, applyClosed g (idType h) p⟩

private def push (m : Term) (σ : Nat → Term) : Nat → Term
  | 0 => m
  | i+1 => σ i

private theorem add {A a : Term} {σ : Nat → Term} (e : MapTo P .only Γ [] σ)
    (v : R P [] a (A.sub σ)) : MapTo P .only (A :: Γ) [] (push a σ) := by
  refine ⟨e.valid, ?_⟩
  intro i U l
  cases l with
  | zero => rw [sub_ren]; exact v
  | succ g => rw [sub_ren]; exact e.vars g

theorem recoverFunction (f : D P [] F Endo) (d : R P [] (point H F) T) : R P [] F Endo := by
  have s := necessary f d
  have h := s.1
  obtain ⟨x, v⟩ := inhabit ⟨H, s⟩ h
  obtain ⟨_, _, a, _, _⟩ := Pair.appInv d
  obtain ⟨_, _, _, g, _⟩ := Pair.appInv a
  obtain ⟨_, _, _, g₁, _⟩ := Repair.generation g
  obtain ⟨_, _, _, g₂, _⟩ := Repair.generation g₁
  obtain ⟨_, _, _, g₃, _⟩ := Repair.generation g₂
  obtain ⟨_, _, u, _, _⟩ := Pair.appInv g₃
  have base : MapTo P .only [] [] var := ⟨valid h, fun g => by cases g⟩
  have m := add (A := star) base h
  have n := add (A := var 0) m v
  have j : R P [] (ident H) ((param H).sub (push x (push H var))) := by
    simp only [param, sub, push, (closed h) _]
    exact idType h
  have a₀ := transport u (add (A := param H) n j)
  rw [(closed f) _] at a₀
  have c := unique functional (Subject.sound a₀) f
  exact Near.finish (k := .only) ⟨_, a₀, c⟩
    (arrowOf (starType _) (starType _) closedStar) (stableStar.prod stableStar)

private theorem atStable (p : Stable T) (d : Final P [] X T) : R P [] X T := by
  obtain ⟨_, q, v⟩ := Repair.drop d
  rwa [p q] at v

theorem postpone (f : D P [] F Endo) (d : D P [] (point H F) star) :
    Final P [] (point H F) star ↔ Final P [] H star ∧ Final P [] F Endo := by
  constructor
  · intro m
    have g := atStable stableStar m
    exact ⟨.inl (parameter g), .inl (recoverFunction f g)⟩
  · rintro ⟨a, b⟩
    exact .inl (pointType ⟨atStable stableStar a, equation f d⟩
      (atStable (stableStar.prod stableStar) b))

/-- The proposed equation cannot hold at any weakly normalizing
    candidate, even without assuming typing. -/
theorem noNormal (e : Conv H (form H star)) (r : Red H V) (v : Stable V) : False := by
  have z : Red (form H star) (form V star) :=
    .pi .refl (.pi .refl (.pi (.pi .refl r) .refl))
  obtain ⟨_, p, q⟩ := Conv.join ((Conv.red r).symm.trans (e.trans (.red z)))
  rw [v p] at q
  obtain ⟨_, _, eq, _, q⟩ := q.pi_inv
  obtain ⟨_, _, rfl, _, q⟩ := q.pi_inv
  obtain ⟨_, _, rfl, q, _⟩ := q.pi_inv
  obtain ⟨_, _, rfl, _, h⟩ := q.pi_inv
  rw [v h] at eq
  have impossible := congrArg sizeOf eq
  simp only [Tm.pi.sizeOf_spec] at impossible
  omega

theorem reject {T : Term} : ¬ D P [] (point star (ident star)) T := by
  intro h
  exact noNormal (equation (idType (starType _)) h) .refl stableStar

/-- This raw return to the same syntax always exists. It is strictly
    weaker than a typing of the cycle. -/
theorem cycle (h : Closed H) :
    ∃ t, Red (point H (ident star)) t ∧ t ≠ point H (ident star) ∧
      Red t (point H (ident star)) := by
  have i := idType (starType .only)
  refine ⟨_, pointStep h (closed i), ?_, .beta⟩
  intro p
  cases p

theorem oneFunction :
    R P [] (ident star) Endo ∧ R P [] star star ∧ Red (app (ident star) star) star :=
  ⟨idType (starType _), starType _, .beta⟩

theorem exactTest (k : Mode) :
    (∃ H T, Has P k [] (point H (ident star)) T) ↔ Uniform k := by
  rw [← (equivalence k).1]
  exact exists_congr (fun _ => test (idType (starType _)))

end FrontierResearch.FeedbackTest
