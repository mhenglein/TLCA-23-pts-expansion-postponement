import FrontierResearch.NormalIdentitySharp

namespace FrontierResearch.NormalPair
open Tm Regular ContextStep
open HeadCall (CanType)
open SortArgument (call five)
open NormalIdentity (family checker)
open Universal (Ω)
open PairWitness (nodes ctx)
open Erasing (One)
universe u v
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e : S}
  {A U V W T I J m a b : Tm S}

/-- In Γ,k,z, write k (λd:e.z e). In the output k is at index 2,
    g at 1, and f at 0. -/
def body (e : S) := app (var 1) (five e)
def output (e : S) := sh (body e)
def fn (e : S) (V : Tm S) := pi V (body e)

theorem count (e : S) : nodes (output e) = 7 := rfl

theorem normal {i j : Nat} (r : Red
    (app (var i) (lam (sort e) (app (var j) (sort e)))) T) :
    T = app (var i) (lam (sort e) (app (var j) (sort e))) := by
  obtain ⟨_,rfl,w⟩ := ContextForce.spine r
  obtain ⟨_,_,rfl,x,y⟩ := Root.fromLam w
  obtain ⟨_,rfl,z⟩ := ContextForce.spine y
  cases x.fromSort
  cases z.fromSort
  rfl

/-- The domains have a common one-step successor. No formation of
    that successor, functionality or normalization is required. -/
structure Input (P : Spec S) (e : S) (Γ : List (Tm S)) (V W : Tm S) : Prop where
  function : R P Γ (fn e V) (sort e)
  argument : R P Γ W (sort e)
  fork : ∃ J, One V J ∧ One W J

theorem assignment (d : Input P e Γ V W) :
    R P (ctx Γ (fn e V) W) PairWitness.call T ↔ T = output e := by
  obtain ⟨_,l,r⟩ := d.fork
  have c := (Conv.red l.red).trans (Conv.red r.red).symm
  rw [PairWitness.principal d.function d.argument (A := V) (B := body e) .nil c]
  exact ⟨fun h => normal (i := 2) (j := 2) h,by rintro rfl; exact .refl⟩

theorem rename (h : One U V) (ρ : Nat → Nat) : One (U.ren ρ) (V.ren ρ) := by
  induction h generalizing ρ with
  | beta => rw [ren_inst]; exact .beta
  | funPos _ i => exact .funPos (i _)
  | arg _ i => exact .arg (i _)
  | ann _ i => exact .ann (i _)
  | body _ i => exact .body (i _)
  | dom _ i => exact .dom (i _)
  | cod _ i => exact .cod (i _)

theorem prepare (r : ContextInput.Rules P e) (i : R P Γ I (sort e))
    (w : R P Γ (PairWitness.hide e A b a) (sort e)) (s : One I (b.inst a)) :
    Input P e (checker e I :: Γ) (sh (family e I)) (sh (PairWitness.hide e A b a)) := by
  have shf (D : Tm S) : sh (family e D) = family e (sh D) := by
    simp only [sh, family, ren, ren_ren]
    rfl
  have t := (valid i).sorts r.ax
  have v := Has.prod t (.wk i t) (r.rule _)
  have k := Has.prod v (.wk t v) (r.rule _)
  have x := Has.wk v k
  have p := Has.wk (.start k) x
  have y := Has.wk x x
  have q := (valid y).sorts r.ax
  have g : R P (sh (family e I) :: checker e I :: Γ) (var 0)
      (sh (sh (family e I))) := .start x
  have j : R P (sh (family e I) :: checker e I :: Γ)
      (sh (sh (family e I))) (sort e) := y
  have eq : sh (sh (family e I)) = family e (sh (sh I)) :=
    (congrArg sh (shf I)).trans (shf _)
  rw [eq] at g j
  have c := Has.app g q
  change R P _ (call e) (((sh (sh I)).ren Nat.succ).inst (sort e)) at c
  rw [inst_ren_succ] at c
  have l : R P (sh (family e I) :: checker e I :: Γ)
      (five e) (family e (sh (sh I))) := .abs (.wk c q) j
  rw [← eq] at l
  have u := Has.app (B := sort e) p l
  have h : One (PairWitness.hide e A b a) (family e (b.inst a)) := by
    unfold family
    change One _ (PairWitness.box e (b.inst a))
    rw [← PairWitness.openBox]
    exact .beta
  exact ⟨.prod x u (r.rule _),.wk w k,_,rename (.cod (rename s Nat.succ)) Nat.succ,
    rename h Nat.succ⟩

end FrontierResearch.NormalPair
