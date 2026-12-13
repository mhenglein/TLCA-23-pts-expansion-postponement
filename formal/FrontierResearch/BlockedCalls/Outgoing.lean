import FrontierResearch.BlockedCalls.Engine

namespace FrontierResearch.BlockedCalls
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent
variable {s : S} {Γ' : List (Tm S)}

/-- Even the inactive supplies have accessible annotations. This
    does not require the annotations to pass this same test. -/
def Checked (m : Tm S) := ∀ Y, Need Y m → Acc Project Y

theorem Checked.noBlocked (k : Checked m) : ∀ Y, ¬ Blocked Y m :=
  fun _ g => g.2 (k _ g.1.need)

private theorem accVar (d : D P (sort s :: Γ) m T)
    (g : D P Γ' a B) (u : Input a) (v : Acc Project a) (h : Acc Project m) :
    Acc Project (m.inst a) := by
  constructor
  rintro X ⟨_,_,k,w⟩
  rcases alternatives d (show Ready (m.inst a) from ⟨_,_,k⟩) with r|r|⟨⟨_,_,p⟩,_⟩
  · exact (transportProject d r h (singleImage g u)).inv ⟨_,_,k,w⟩
  · exact v.inv ⟨_,_,suffix (mapHead r (single a)) k,w⟩
  cases p with | cons j _ => cases j

private theorem feedUnique {a' n' : Tm S} (p : Feed m a n) (q : Feed m a' n') :
    a = a' ∧ n = n' := by
  induction p generalizing n' with
  | root => cases q with | root => exact ⟨rfl,rfl⟩ | left t => cases t
  | left _ ih =>
    cases q with
    | root => contradiction
    | left t =>
      obtain ⟨e,rfl⟩ := ih t
      exact ⟨e,rfl⟩

private theorem inspectFeed (k : Feed m a n)
    (v : ∀ Y, a = ident Y → Acc Project Y) (g : Checked n) : Checked m := by
  rintro Y ⟨r,_,_,j,w,t⟩
  cases j with
  | nil => exact v _ (feedUnique k w).1
  | cons z p =>
    obtain ⟨_,h⟩ := argument z
    cases (feedUnique k h).2
    exact g _ ⟨r,_,_,p,w,t⟩

private theorem feedTyped (h : Feed m a n) (d : D P Γ m T) : ∃ A, D P Γ a A := by
  induction h generalizing T with
  | root => cases view d with | app _ p _ => exact ⟨_,p⟩
  | left _ ih => cases view d with | app f _ _ => exact ih f

/-- Check a single ready open expression. The sort slot may
    receive a non-normalizing term. -/
theorem Checked.atSort (d : D P (sort s :: Γ) m T) (r : Ready m) (h : Checked m)
    (g : D P Γ' a B) (u : Input a) (v : Acc Project a) :
    Checked (m.inst a) := by
  obtain ⟨A,C,k⟩ := r
  generalize e : pi A C = t at k
  induction k with
  | nil =>
    subst_vars
    rintro Y ⟨_,_,_,j,w,_⟩
    cases j with | nil => cases w | cons z _ => cases z
  | @cons m n t z q ih =>
    obtain ⟨y,f⟩ := argument z
    apply inspectFeed (f.map (single a))
    · intro Y l
      obtain ⟨_,p⟩ := feedTyped f d
      cases y with
      | var i =>
        cases i with
        | zero => exact u.2 _ l
        | succ => cases l
      | lam X b =>
        obtain ⟨rfl,j⟩ := Tm.lam.inj l
        cases (fresh (single a)).fixed j
        cases view p with
        | abs _ t₀ _ =>
          obtain ⟨_,x⟩ := domain t₀
          apply accVar x g u v
          constructor
          rintro V ⟨_,_,k,w⟩
          subst t
          exact (h _ ⟨⟨_,_,k⟩,_,_,.nil,f,⟨_,_,q⟩⟩).inv ⟨_,_,k,w⟩
      | _ => cases l
    apply ih (Subject.reduction d z.red) _ e
    rintro Y ⟨r,_,_,j,w,u⟩
    exact h _ ⟨r,_,_,.cons z j,w,u⟩

/-- A prefix with no ready identity arguments. This also excludes
    the possibility of any other supply on the same prefix. -/
inductive Silent : Tm S → Tm S → Prop
  | nil {m : Tm S} : Silent m m
  | cons {m n p a : Tm S} : Feed m a n → (∀ Y, a = ident Y → ¬ Ready Y) →
      Silent n p → Silent m p

private theorem skip {R : Tm S → Tm S → Tm S → Prop}
    (f : ∀ {x y z}, R x y z → Feed x y z) (p : Silent m n) (d : Ready Y)
    (h : ∃ x z, Head m x ∧ R x (ident Y) z ∧ Ready z) :
    ∃ x z, Head n x ∧ R x (ident Y) z ∧ Ready z := by
  induction p with
  | nil => exact h
  | cons k r _ ih =>
    obtain ⟨_,_,j,w,t⟩ := h
    cases j with
    | nil => exact (r _ (feedUnique k (f w)).1 d).elim
    | cons z p =>
      obtain ⟨_,v⟩ := argument z
      cases (feedUnique k v).2
      exact ih ⟨_,_,p,w,t⟩

theorem Silent.need (p : Silent m n) (h : Need Y m) : Need Y n :=
  ⟨h.1,skip (R := Feed) (fun k => k) p h.1 h.2⟩

theorem Silent.active (p : Silent m n) (h : Active Y m) : Active Y n :=
  ⟨h.1,skip (R := Consume) Consume.feed p h.1 h.2⟩

theorem throughFree (k : Head m n) (u : FreeOfId m = true)
    (w : ∀ Y, a = ident Y → ¬ Ready Y) : Silent (m.inst a) (n.inst a) := by
  induction k with
  | nil => exact .nil
  | cons e j ih =>
    obtain ⟨x,p⟩ := argument e
    apply Silent.cons (p.map (single a)) _ (ih (freeHead u (.cons e .nil)))
    intro Y q
    have free : FreeOfId x = true := by
      clear e j ih q
      induction p with
      | root => exact (Bool.and_eq_true _ _).mp u |>.2
      | left _ t => exact t ((Bool.and_eq_true _ _).mp u |>.1)
    cases x with
    | var i => cases i with | zero => exact w Y q | succ => cases q
    | lam X b =>
      obtain ⟨_,z⟩ := Tm.lam.inj q
      cases (fresh (single a)).fixed z
      cases (Bool.and_eq_true _ _).mp free |>.2
    | _ => cases q

private theorem strict (W : Nat → Tm S)
    (k : ∀ i, ∃ z, WeakHead.Step (W i) z ∧ Head z (W (i+1))) (i : Nat) :
    ¬ Ready (W i) := by
  rintro ⟨A,B,p⟩
  suffices ∀ {x y : Tm S}, Head x y → y = pi A B → ∀ j, ¬ Head x (W j)
      from this p rfl i .nil
  intro x y h
  induction h with
  | nil =>
    intro e j t
    obtain ⟨_,z,_⟩ := k j
    suffices ∀ {x y : Tm S}, Head x y → x = pi A B → ∀ {a}, ¬ WeakHead.Step y a
      from this t e z
    rintro x y h rfl _ a
    cases h with
    | nil => cases a
    | cons z _ => cases z
  | cons z p ih =>
    intro e j t
    obtain ⟨_,d⟩ := argument z
    cases t with
    | nil =>
      obtain ⟨_,f,q⟩ := k j
      obtain ⟨_,l⟩ := argument f
      cases (feedUnique d l).2
      exact ih e (j+1) q
    | cons r q =>
      obtain ⟨_,l⟩ := argument r
      cases (feedUnique d l).2
      exact ih e j q

theorem handlerReady (W : Nat → Tm S) (x : D P (sort s :: Γ) b T)
    (j : ∀ i, Head (W i) (app (lam (sort s) b) (W (i+1)))) (i : Nat)
    (r : Ready (W i)) : Ready b := by
  obtain ⟨_,_,q⟩ := r
  have l : Ready (b.inst (W (i+1))) := ⟨_,_,suffix ((j i).trans (.cons .root .nil)) q⟩
  rcases alternatives x l with h|h|⟨⟨_,_,p⟩,_⟩
  · exact h
  · apply False.elim
    refine strict W ?_ i ⟨_,_,q⟩
    intro n
    have e : Head (b.inst (W (n+1))) (W (n+1)) := mapHead h (single _)
    have p := j n
    generalize a : W n = m at p ⊢
    cases p with
    | nil => exact ⟨_,.root,e⟩
    | cons k p => exact ⟨_,k,p.trans (.cons .root e)⟩
  cases p with | cons z _ => cases z

/-- The handler also controls outgoing edges. Even if the run
    has an infinite Need chain, none can be Blocked. -/
theorem outgoing (U : Nat → Tm S) (d : D P (L :: Γ) (U 0) T)
    (u : FreeOfId (U 0) = true)
    (next : ∀ i, Head (U i) (app (var 0) (U (i+1))))
    (g : D P Γ (lam (sort s) b) L) (c : Clean b) (v : Acc Project b)
    (ch : Checked b) (i : Nat) :
    Checked ((U i).inst (lam (sort s) b)) := by
  let f := lam (sort s) b
  let W := fun i => (U i).inst f
  by_cases r : Ready (W i)
  case neg =>
    rintro Y ⟨_,_,_,p,w,_,_,z⟩
    exact (r ⟨_,_,p.trans (.cons w.step z)⟩).elim
  have j : ∀ i, Head (W i) (app f (W (i+1))) :=
    fun i => mapHead (next i) (single f)
  obtain ⟨_,_,t⟩ := (engineInput U d u next g c (i+1)).2.1
  have y := (engineInput U d u next g c (i+1)).2.2
  have silent : Silent (W i) (app f (W (i+1))) := by
    apply throughFree (next i) (engineInput U d u next g c i).1
    rintro Y e ⟨_,_,p⟩
    unfold f at e
    cases e
    cases p with | cons z _ => cases z
  suffices Checked (app f (W (i+1))) from fun _ h => this _ (silent.need h)
  apply inspectFeed Feed.root y.2
  cases view g with
  | abs x _ _ =>
    exact ch.atSort x (handlerReady W x j i r) t y (engine U d u next g c v _)

end FrontierResearch.BlockedCalls
