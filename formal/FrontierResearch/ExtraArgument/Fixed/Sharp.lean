import FrontierResearch.ExtraArgument.Fixed.Tagged

namespace FrontierResearch.ExtraArgument.Fixed
open Tm Regular Uniqueness FiniteTable
open Guard (changeSort)
open PairWitness (up)
open HeadCall (CanType)
universe u

/-- One judgment packages the two declarations U,V and the internal
    rule used to form Πd:s.V. Only the context and the inner subject
    must round-trip. -/
def Need {I : Type} (P : Spec I) :=
  ∀ {Γ U V s t}, R P (U :: Γ) (up (pi (sort s) (up V))) (sort t) →
    Conv V U → CanType P (U :: Γ) (Early.lastArg s)

section
variable {a : Table Nat} {G : List (Tm Nat)} {m X : Tm Nat}

private theorem inject (d : R a.spec G m X) :
    R Θ (G.map (changeSort (code a))) (changeSort (code a) m) (changeSort (code a) X) :=
  translate (code a) (fun h => ⟨rfl,h⟩) (fun h => ⟨rfl,rfl,h⟩) d

private theorem prior (v : Valid a.spec .only G) : Prior (G.map (changeSort (code a))) := by
  induction G with
  | nil => exact ⟨valid (show R Θ [] E E from .ax gate.base), by intro _ _ l; cases l⟩
  | cons U G ih =>
    obtain ⟨_,u⟩ := ProductHead.previous (v.vars .zero)
    exact (ih (valid u)).more (inject u) (taggedWorks ⟨_,_,rfl⟩ (inject u))

private theorem composition (a : Table Nat) :
    changeSort (code a) = changeSort PairWitness.old ∘ changeSort (Universal.tag a) := by
  funext m
  induction m <;> simp_all [changeSort, Function.comp_apply, code]

private theorem retrieve {s : Nat}
    (c : CanType Θ (G.map (changeSort (code a))) (Early.lastArg (code a s))) :
    CanType a.spec G (Early.lastArg s) := by
  rw [composition, ← List.map_map] at c
  have y := PairWitness.projectRecover (P := Universal.Ω) (e := none)
    (Γ := G.map (changeSort (Universal.tag a))) (X := Early.lastArg (Universal.tag a s))
    ContextForce.rules.ax (ContextForce.rules.rule none) ⟨_,.refl,c⟩
  obtain ⟨_,d,_,h⟩ := y
  rw [Early.fixedNormal d] at h
  have b := translate (Universal.select a) (Universal.projectAx a) (Universal.projectRule a) h
  have w := congrFun (Universal.retraction a) (Early.lastArg s)
  change changeSort (Universal.select a) (Early.lastArg (Universal.tag a s)) =
    Guard.up (Early.lastArg s) at w
  rw [List.map_map, Universal.retraction, w] at b
  have old : Guard.Old (G.map Guard.up) := by
    intro y l
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp l
    exact Guard.cleanUp _
  have t := (Guard.reflectExtension 0 b old (Guard.cleanUp _)).2
  have e' : Guard.back 0 ∘ Guard.up = id := funext (Guard.backUp (0 : Nat))
  rw [List.map_map, e', List.map_id, Guard.backUp] at t
  exact ⟨_,t⟩

theorem atTable (test : SharpTest) (a : Table Nat) : Need a.spec := by
  intro G U V s t d c
  obtain ⟨i,u⟩ := ProductHead.previous d
  have l := Thin.drop (valid u) d (Red.refl (t := up (pi (sort s) (up V))))
  change R a.spec G (((pi (sort s) (up V)).ren Nat.succ).ren Nat.pred) (sort t) at l
  rw [Thin.lower] at l
  obtain ⟨_,p,h,x,z⟩ := Pair.form l
  have v := Thin.drop (valid u) x (Red.refl (t := up V))
  change R a.spec G ((V.ren Nat.succ).ren Nat.pred) (sort p) at v
  rw [Thin.lower] at v
  cases view (Subject.sound h) with
  | ax f eq =>
    cases sortEq eq
    exact retrieve (a := a) (G := U :: G)
      (fromTagged test (prior (valid u)) ⟨a,s,rfl⟩ ⟨a,i,rfl⟩ ⟨a,p,rfl⟩ ⟨a,t,rfl⟩
        (t := code a _) ⟨rfl,f⟩ ⟨rfl,rfl,z⟩ (inject v) (inject u) (Guard.converts _ c))

end

section
variable {I J : Type} {P : Spec I} {Q : Spec J} {Γ : List (Tm I)} {U V : Tm I} {s t : I}

private theorem decodeNeed (h : Need Q) (f : I → J) (g : J → I)
    (d : R Q ((U :: Γ).map (changeSort f)) (changeSort f (up (pi (sort s) (up V))))
      (changeSort f (sort t))) (c : Conv V U)
    (x : ∀ {a b}, Q.ax a b → P.ax (g a) (g b))
    (y : ∀ {a b k}, Q.rule a b k → P.rule (g a) (g b) (g k))
    (l : ((U :: Γ).map (changeSort f)).map (changeSort g) = U :: Γ)
    (r : changeSort g (changeSort f (Early.lastArg s)) = Early.lastArg s) :
    CanType P (U :: Γ) (Early.lastArg s) := by
  simp only [List.map_cons, up, Guard.renames, changeSort] at d
  obtain ⟨_,z⟩ := h d (Guard.converts f c)
  have b := translate g x y z
  change R P (((U :: Γ).map (changeSort f)).map (changeSort g))
    (changeSort g (changeSort f (Early.lastArg s))) _ at b
  rw [l,r] at b
  exact ⟨_,b⟩

theorem finite (test : SharpTest) {n : Nat} (a : Table (Fin (n+1))) : Need a.spec := by
  intro Γ U V s t d c
  let f := @Fin.val (n+1)
  let g : Nat → Fin (n+1) := fun i => if w : i < n+1 then ⟨i,w⟩ else 0
  have inv (s : Fin (n+1)) : g (f s) = s := by simp only [g, f, dif_pos s.isLt]
  have back (x : Tm (Fin (n+1))) := roundTrip (g := g) (f := f) x (fun s _ => inv s)
  have keep : In a a.spec := ⟨fun w => w, fun w => w⟩
  obtain ⟨x,y⟩ := decode (g := g) (f := f) keep (fun s _ => inv s)
  have v : changeSort g ∘ changeSort f = id := funext back
  exact decodeNeed (atTable test _) f g (encode f d) c x y
    (by rw [List.map_map, v, List.map_id]) (back _)

theorem transferNeed [DecidableEq I] (test : SharpTest) : Need P := by
  intro Γ U V s t d c
  obtain ⟨_,a,f,g,w,x,y,l,r⟩ := number t d (Early.lastArg s)
  exact decodeNeed (finite test a) f g w c x y l r
end

theorem sharpCriterion : (∀ (I : Type u) (P : Spec I), EP P) ↔ SharpTest := by
  constructor
  · intro ep Γ s Z _ _ u
    obtain ⟨_,d⟩ := callOrdinary u
    exact Early.termCriterion.mp ep ((valid u).extend u) d
  · intro test
    apply PairWitness.fixed.mpr
    intro Γ A b a I v u j
    have c := PairWitness.join e A j.red
    have x := (valid v).sorts gate.start
    have z := Has.wk (Has.prod x (.wk v x) gate.left) u
    have h := transferNeed test z c
    exact (PairWitness.exactTest gate v u c).mpr ((Early.demand gate u).mp h)

theorem sharpFailure : (¬ ∀ (I : Type u) (P : Spec I), EP P) ↔
    ∃ Γ s Z, Tagged s ∧ Prior Γ ∧ R Θ Γ (call s Z) E ∧ Ordinary Γ (call s Z) ∧
      ¬ Answer Γ (call s Z) ∧ ¬ CanType Θ Γ (inner s) := by
  rw [sharpCriterion]
  constructor
  · intro b
    refine Classical.byContradiction fun h => ?_
    apply b
    intro Γ s Z a g t
    refine Classical.byContradiction fun no => ?_
    exact h ⟨_,_,_,a,g,t,callOrdinary t,no,fun z => no ((callExact t).mpr z)⟩
  · rintro ⟨_,_,_,a,g,t,_,h,_⟩ b
    exact h (b a g t)

/-- Prior can be read literally at each original declaration. -/
theorem Prior.consIff {Γ : List T} {U : T} (v : Valid Θ .only (U :: Γ)) :
    Prior (U :: Γ) ↔ Prior Γ ∧ Works Γ U := by
  obtain ⟨_,u⟩ := ProductHead.previous (v.vars .zero)
  have drop {X : T} (h : Supplies (U :: Γ) (up X)) : Supplies Γ X := by
    obtain ⟨_,l,t⟩ := h
    have w := l.ren Nat.pred
    unfold up at w
    rw [Thin.lower] at w
    exact ⟨_,w,Thin.drop (valid u) t l⟩
  have rise {X : T} (d : Wants Γ X) : Wants (U :: Γ) (up X) := by
    obtain ⟨_,c,h⟩ := d
    exact ⟨_,Spines.convRen c Nat.succ,.wk h (Subject.sound u)⟩
  constructor
  · intro h
    refine ⟨⟨valid u,?_⟩,fun d => (Early.demand gate u).mpr
      (drop ((h.entries .zero).2 (rise ((wants u).mpr d))))⟩
    intro j X l
    obtain ⟨⟨s,b⟩,g⟩ := h.entries (.succ l)
    have k := Thin.drop (valid u) b (Red.refl (t := up X))
    change R Θ Γ ((X.ren Nat.succ).ren Nat.pred) (sort s) at k
    rw [Thin.lower] at k
    exact ⟨⟨_,k⟩,fun d => drop (g (rise d))⟩
  · exact fun ⟨p,w⟩ => p.more u w

theorem priorIff {Γ : List T} (v : Valid Θ .only Γ) :
    Prior Γ ↔ ∀ Δ U Ξ, Γ = Ξ ++ U :: Δ → Works Δ U := by
  induction Γ with
  | nil =>
    refine ⟨?_,fun _ => ⟨v,by intro _ _ l; cases l⟩⟩
    intro h Δ U Ξ l
    cases Ξ <;> cases l
  | cons U Γ ih =>
    obtain ⟨_,u⟩ := ProductHead.previous (v.vars .zero)
    rw [Prior.consIff v, ih (valid u)]
    constructor
    · rintro ⟨a,b⟩ Δ V (_|⟨A,Ξ⟩) eq
      · cases eq; exact b
      · exact a _ _ Ξ (List.cons.inj eq).2
    · exact fun h => ⟨fun _ _ Ξ eq => h _ _ (U :: Ξ) (congrArg (List.cons U) eq),
        h Γ U [] rfl⟩

theorem fixedSharp : Early.FixedTerm Θ r ↔ SharpTest :=
  Early.termCriterion.{0}.symm.trans sharpCriterion

end FrontierResearch.ExtraArgument.Fixed
