import FrontierResearch.BlockedCalls.LossChain.Closed

namespace FrontierResearch.BlockedCalls.LossChain
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
open FrontierResearch.Loop
open WrappedCalls.Checks WrappedCalls.Projection WrappedCalls.Descent
open Delay (P)
variable {m A B R₀ : Term}

def put (Y : Term) := app (lam (arr base base) body) (ident Y)
def callAt (A : Term) := app (var 0) ((app inhabitant A).ren Nat.succ)
def pack (m A R₀ : Term) := pi (app (lam R₀ s) (lam m (callAt A))) s

private theorem sortOf (d : D P [] m A) : D P [] A s := by
  rcases regular d with ⟨_,rfl⟩|⟨_,h⟩
  · exact .ax trivial
  exact h

private theorem probeTyped (d : D P [] m s) (p : Head m (pi A B)) :
    ∃ R₀, D P [] (pack m A R₀) s := by
  have h := Subject.reduction d p.red
  obtain ⟨_,a⟩ := domain h
  have u : D P [] (app inhabitant A) A := .app (Subject.sound inhabit.1) a
  have k : D P [m] (var 0) ((pi A B).ren Nat.succ) :=
    .conv rfl (.start d) (.wk h d) (.red (p.red.ren _))
  have v := Has.app k (Has.wk u d)
  obtain ⟨T,b⟩ : ∃ T, D P [] (lam m (callAt A)) T := by
    refine ⟨_,.abs (s := ()) v (.prod (t := ()) d ?_ trivial)⟩
    rcases regular v with ⟨_,eq⟩|⟨_,g⟩
    · rw [eq]; exact (valid v).sorts trivial
    exact g
  have l := sortOf b
  have j : D P [T] s s := .wk (.ax trivial) l
  have f : D P [] (lam T s) (pi T s) := .abs (s := ()) j (.prod l j trivial)
  have r : D P [] (app (lam T s) (lam m (callAt A))) s := .app f b
  exact ⟨T,.prod (t := ()) r (.wk (.ax trivial) r) trivial⟩

private theorem receive (d : D P [] m s) (v : Red m base) :
    D P [] (put m) s := by
  have c : R P [] (lam (arr base base) body) (arr (arr base base) s) :=
    Certify.sound (k := 21) ⟨fun t => .ax t,fun t => by cases t⟩ rfl
  have i : D P [] (ident m) (arr m m) :=
    .abs (s := ()) (.start d) (.prod d (.wk d d) trivial)
  have b : D P [] (arr base base) s := Subject.sound (Certify.certificate (k := 10) rfl)
  exact .app (Subject.sound c) (.conv rfl i b (.red (.pi v (v.ren _))))

/-- A normalizable identity annotation and an actual Blocked edge
    would suffice. This particular source would have no Loss edge. -/
def NormalEdge :=
  ∃ X Y, Red (pi X Y) base ∧ D P [] (pi X Y) s ∧ D P [] (put (pi X Y)) s ∧
    Blocked (pi X Y) (put (pi X Y)) ∧ Acc Blocked (put (pi X Y)) ∧
    (∀ Z, ¬ Loss P [] Z (put (pi X Y))) ∧ Move false base (put (pi X Y))

private theorem one {X Y Z : Term} (g : Need Z (put (pi X Y))) : Z = pi X Y := by
  obtain ⟨_,_,_,j,k,_⟩ := g
  cases j with
  | nil => cases k with | root => rfl | left t => cases t
  | cons t j =>
    cases t with
    | left t => cases t
    | root => cases j with | cons t _ => cases t | nil => cases k

private theorem witness {X Y : Term} (d : D P [] (pi X Y) s)
    (v : Red (pi X Y) base) (p : ¬ Acc Project (pi X Y)) : NormalEdge := by
  have j : Head (put (pi X Y)) (ex (((pi X Y).ren Nat.succ).ren Nat.succ)) :=
    .cons .root .nil
  have a : Active (pi X Y) (put (pi X Y)) :=
    ⟨⟨_,_,.nil⟩,_,_,.nil,.root (Hit.may (.cod (.right (.body .here)))),_,_,.nil⟩
  refine ⟨X,Y,v,d,receive d v,⟨a,p⟩,?_,?_,⟨_,_,j,.inr (.inr (.inl
    ⟨rfl,.inr ⟨_,.here,by intro e; cases e⟩⟩))⟩⟩
  · constructor
    intro z h
    cases one h.1.need
    exact clearPi true X Y
  · intro z g
    cases one (active g).need
    exact p (Covered.accessible ⟨_,_,.nil,(child g).2.1⟩)

/-- The normalization concerns only the supplied product. Closure of
    the context is obtained before this packing operation. -/
theorem normalized : (∃ Δ, Run P Δ (Loss P Δ)) ↔ NormalEdge := by
  constructor
  · intro r
    obtain ⟨Z,z⟩ := closedTarget.mp r
    obtain ⟨d,p,_⟩ := z 0
    have e : Ready (Z 0) := by
      apply Classical.byContradiction
      intro no
      exact p (.intro _ (by rintro _ ⟨_,_,j,_⟩; exact (no ⟨_,_,j⟩).elim))
    obtain ⟨A,B,k⟩ := e
    obtain ⟨T,h⟩ := probeTyped d k
    exact witness h (.pi .beta .refl)
      (fun u => p (u.inv ⟨_,_,.nil,.inl (.inr (.inl (.direct (.inl rfl))))⟩))
  rintro ⟨_,_,_,_,t,b,_⟩
  exact oneEdge.mpr ⟨_,_,t,b⟩


theorem simpleTarget :
    (∃ Δ, Run P Δ (Loss P Δ)) ↔
      ∃ X Y, D P [] (pi X Y) s ∧ Red (pi X Y) base ∧ ¬ Acc Project (pi X Y) := by
  constructor
  · intro h
    obtain ⟨_,_,r,d,_,g,_⟩ := normalized.mp h
    exact ⟨_,_,d,r,g.2⟩
  rintro ⟨_,_,d,r,h⟩
  exact normalized.mpr (witness d r h)

private def L₀ := arr base base
private def K₀ := pi base (pi base base)
private def marked := lam (markType () K₀ base base s L₀) body

/-- Direct checks of a translated trigger including both report
    mechanisms and the actual supply of a literal identity. -/
theorem markerControl :
    R P [] (app marked (ident base)) s ∧
    Coat (lam L₀ body) marked ∧ ¬ QuietBody body ∧
    Report base marked ∧ Select true base marked ∧
    Active base (app marked (ident base)) ∧ ¬ Blocked base (app marked (ident base)) := by
  have t : Hit 0 body := .cod (.right (.body .here))
  have p : Coat base base := .pi .sort .sort
  have q : Coat body body := by
    refine .pi (.pi (.pi p .sort) .sort) (.app .var (.plain p (.app (.app .var .var) .sort) ?_))
    intro σ h
    have d : D P [base,arr (arr base s) s,L₀] callBody s := by
      have a : R P [] L₀ s := Certify.certificate (k := 10) rfl
      have g : R P [L₀] (arr (arr base s) s) s :=
        Certify.sound (k := 15) (valid (Has.start a)) rfl
      have j : R P [arr (arr base s) s,L₀] base s :=
        Certify.sound (k := 10) (valid (Has.start g)) rfl
      exact Subject.sound (Certify.sound (k := 10) (valid (Has.start j)) rfl)
    cases h.reflect (fresh σ) d rfl with
    | left e => cases e with | left r => cases r | right r => cases r
    | right e => cases e
  refine ⟨Certify.certificate (k := 20) rfl,.tag (.pi p p) q (by intro e; cases e) .nil .nil p,
    ?_,?_,?_,⟨⟨_,_,.nil⟩,_,_,.nil,.root t.may,_,_,.nil⟩,?_⟩
  · intro u
    exact u var t
  · exact .inr (.inl (.inl (.inr (.inr (.inr (.inl (.direct (.inr (.inl rfl)))))))))
  · exact .inr (.inl (.inl (.inr (.inr (.inr (.inl ⟨rfl,.inl (.inr (.inl rfl))⟩))))))
  · exact fun h => h.2 (Covered.accessible ⟨_,_,.nil,.pi .sort .sort⟩)

end FrontierResearch.BlockedCalls.LossChain