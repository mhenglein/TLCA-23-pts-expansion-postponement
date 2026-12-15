# Carrying a value at product formation

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7737856767) · [Problem](../research/problem.md)

## Route before investigation

Can we produce both a type and a value at the type from one ordinary derivation, without ever having to [project them from one code](2026-12-15-typing-both-components-of-a-call.md#second-test-the-missing-projection)? In ★ write e for the sort. Use

    j : ΠT:e.(e → T) → e
    g : ΠT:e.Πf:(e → T).j T f .

Start with a type computation as in [C018](../research/claims/C018.md). Try to translate it so that a step returning a product with the next type X in its domain returns the type j A (λd:e.b) and value g A (λd:e.b) where A,b are obtained from X. First check the translated assignment, application, variable declarations and the single axiom e:e. Compare the [old product translation](2026-12-15-products-as-programs.md), the [period obstruction](2026-12-15-typing-both-components-of-a-call.md#sixth-test-a-finite-period-of-any-length) and [the dependent return](2026-12-15-actual-applications.md#outcome-and-next-question). A productive head computation alone does not establish an R obstruction. Conversely a positive proof needs exact domain transport despite an arbitrary dependent suffix. Test both implications, with the [paired-binder limit](2026-12-14-head-test-limit.md). Pivot within eight unsuccessful tests.

## First test. A telescope with two ordinary pairs

Work in ordinary ★ throughout this construction. Pairing is just syntax. For two independent types L,M use

    L × M = ΠR:e.(L → M → R) → R
    ⟨a,b⟩ = λR:e.λk:(L → M → R). k a b
    fst p = p L (λx:L.λy:M.x)          snd p = p M (λx:L.λy:M.y).

Every occurrence is written with its actual L,M from the typing being used. Both projections of a constructed pair return the appropriate field by head steps without inspecting it. These are the only pair laws used, in particular no eta law.

A first attempt was to give each ordinary type A a predicate P on A, a second predicate Q on elements x:A and proofs y:P x, and a separate type T with value b:T. Putting T,b together as a single package and asking to read b at its projected type fails the earlier test. Instead put T **in the first pair** and b **in the second**, at a type which refers to the first pair. The predicates must account also for those extra data when supplying an argument.

### The three entries

A translated type A consists of three actual terms A₀,A₁,A₂, with

    A₀ : e
    A₁ : (A₀ → e) × e
    A₂ : (Πx:A₀.C₁(A,x) → e) × T(A)

where we use the following expressions, in dependency order.

    P(A) = fst A₁                     T(A) = snd A₁
    C₁(A,x) = P(A) x × e
    Q(A) = fst A₂                     b(A) = snd A₂
    C₂(A,x,y) = Q(A) x y × snd y      for y : C₁(A,x).

Thus b(A) has type T(A). A translated term m at A consists of

    m₀ : A₀
    m₁ : C₁(A,m₀)
    m₂ : C₂(A,m₀,m₁).

Write x:A for the whole input telescope x₀,x₁,x₂ of this form in the following **translated** calculations. It can be added to any already translated context, and the three variables form a term at A. Most importantly a map giving **three successive terms** of precisely those types substitutes into all the displayed expressions. This is ordinary simultaneous substitution, with the second and third types already using the earlier images when appropriate. Products, terms and arrows in formulas for the entries themselves are ordinary syntax with one variable at a binder unless three are explicitly indicated.

### The self-typed sort

Take the following type s in the translated calculation.

    s₀ = e
    s₁ = ⟨λX:e.X → e, e⟩
    s₂ = ⟨λX:e.λY:((X → e) × e).Πx:X.(fst Y x × e) → e, e⟩ .

The type of s₁ is (e → e) × e. The first component of s₂ indeed expects X:e and Y:C₁(s,X), since C₁(s,X) converts to (X → e) × e. The second is e:T(s). In general

    C₁(s,X)   ≡ (X → e) × e
    C₂(s,X,Y) ≡ (Πx:X.(fst Y x × e) → e) × snd Y .

Consequently the three requirements for **a term at s** are exactly those for **a translated type** up to ordinary conversion. In particular s itself is such a term. There is no iteration to a larger number of entries on typing the sort.

## Second test. Application with the entire dependent codomain

Let A be a translated type and B a translated type under x:A. In this test use the following answer at a product, independent of its codomain.

    T′ = j T(A) (λd:e.b(A))
    b′ = g T(A) (λd:e.b(A)) .

These have types e and T′ by the two ordinary declarations. Write B[x] to show where all three input names are in scope and f₁·x for (fst f₁) x₀ x₁ x₂. Form a translated product H as follows. The notation Π[x:A] binds the entire three-entry telescope, and λ[x:A] below does likewise.

    H₀ = Πx₀:A₀.B₀
    H₁ = ⟨λf₀:H₀.Π[x:A]. C₁(B[x],f₀ x₀), T′⟩
    H₂ = ⟨λf₀:H₀.λf₁:C₁(H,f₀).
                      Π[x:A]. C₂(B[x],f₀ x₀,f₁·x), b′⟩ .

In the first line B₀ must not use x₁,x₂. We maintain the invariant that **all zeroth entries** use only zeroth entries of context variables. All the operations here preserve it. Restrict input types and terms to these data, using an ordinary zeroth typing in the corresponding zeroth context. This also makes the first line well typed without strengthening at this point. In the last line C₁(H,f₀) uses just H₀ and H₁. The input f₁ has first component of the required product type by reduction of P(H) f₀. Hence f₁·x has type C₁(B[x],f₀ x₀). In particular its second projection is a type, as required by C₂. Also T(H) reduces to T′. This verifies formation in ordinary typing.

For f at H and a at A form the following term at B[a].

    (f a)₀ = f₀ a₀
    (f a)₁ = (fst f₁) a₀ a₁ a₂
    (f a)₂ = (fst f₂) a₀ a₁ a₂ .

The required type of the last term is exactly what comes back from Q(H) f₀ f₁ after instantiation. Its second field has type **snd ((fst f₁) a₀ a₁ a₂)**. No separately projected function from one dependent package is needed. All three inputs to the first component of f₁ are necessary in general, since B₁ itself may use x₂.

Conversely given a term m at B under x:A, an abstraction at H is

    (λx.m)₀ = λx₀:A₀.m₀
    (λx.m)₁ = ⟨λ[x:A].m₁, e⟩
    (λx.m)₂ = ⟨λ[x:A].m₂, e⟩ .

Here C₁(H,(λx.m)₀) requires a pair with second field of type e, and C₂ requires its second field at type the second projection of the preceding pair, reducing to e. In the first field of the last line, the required f₁·x reduces to m₁, and f₀ x₀ reduces to m₀. Hence these are the actual dependent types of the displayed entries. For an application of this abstraction all three entries reduce to the corresponding entries of m[a], using just projections at pairs and ordinary beta. The outer operations on a term which is itself a type use the very same formulas.

### Scope of the translation

In what follows a typed calculation always specifies the translated product used at an application. Use componentwise beta conversion of triples. All formulas are congruent for it, including the written field types in the Church projections, and commute with substitution when the chosen presentations are carried along. The typing at a componentwise convertible translated type follows by ordinary conversion in order, since the types C₁ and C₂ are convertible and sorted. The abstraction and application equations give beta conversion of triples also **in** any of these calculations.

We use these operations on an explicit typed calculation below. This does not silently treat a Church projection at an arbitrary variable as independent of its field annotations. Nor do we assume a general theorem about lifting unannotated conversion proofs. The required conversions in the example are derived using the displayed typed operations, substitution, congruence and beta alone.

## Third test. Infinite ordinary calls with dependent returns

**Result.** In the ordinary context j,g above there is an infinite sequence

    bᵢ ⇝ g Tᵢ₊₁ (λd:e.bᵢ₊₁)         bᵢ : Tᵢ
    Tᵢ ⇝ j Uᵢ₊₁ (λd:e.cᵢ₊₁)         Tᵢ : e .

In the second line Uᵢ₊₁ ≡ Tᵢ₊₁ and cᵢ₊₁ ≡ bᵢ₊₁. All d are unused. Thus one term supplies the [literal value observation](2026-12-15-typing-both-components-of-a-call.md#first-test-what-the-given-type-records) at every finite depth. There are no constants beyond the variables j,g.

### A typed input calculation

Use the [Barthe–Coquand calculation of C018](../research/claims/C018.md#a-loop-with-a-visible-identity) in the operations of test two. In this paragraph **all expressions denote triples**, all bindings including the abbreviated arrows use these products and abstractions, and all applications and substitutions use the whole input. In particular the sort is s. Here is the calculation with the simpler product constructor.

    P X = X → s                 N X = P (P X)
    U = ΠX:s.(N X → X) → N X
    τ = λt:N U.λX:s.λf:N X → X.λp:P X. t (λw:U.p (f (w X f)))
    σ x = x U τ                 D x = τ (σ x)
    p⁺ = λx:U.p (D x)           S c = λp:P U.c p⁺
    J p = Πx:U.σ x p → p x      Ω = τ (λp:P U.J p)
    E x = Πp:P U.σ x p → p (D x)
    Δ = λx:U.E x → s
    F = λt:s.Πz:t.s
    C = λp:P U.λh:J p.h Ω h⁺
    H = λx:U.λy:σ x Δ.λc:E x.F (c Δ y (S c))
    M = C Δ H (S C) .

Check U:s from s:s and the product operation. In the body of τ, w X f has type N X, so f returns X, p returns s, and t on the resulting predicate returns s. Hence τ : N U → U. For x:U we get σ x:N U and D x:U. For p:P U this gives p⁺:P U and J p:s, and Ω:U follows. Likewise E x:s and Δ:P U. The only special equations needed are

    σ (D x) p ≡ σ x p⁺           σ Ω p ≡ J (p⁺).

The first follows by applying τ with t = σ x to U, τ and p, the second by applying it with t = λp:P U.J p. The intermediate predicate λw:U.p (τ (w U τ)) is p⁺ with these application choices. These are equations of triples by the beta and substitution laws. An application in σ uses the displayed U followed by the indicated arrow after instantiation.

For h:J p the type of h⁺ is Πx:U.σ (D x) p → p (D x). It converts to J (p⁺) and hence to σ Ω p. This gives C the type Πp:P U.J p → p Ω. In E x the same equations give S c a type convertible to E (D x), since the domain is σ x p⁺ and the result is p⁺ (D x). Thus c Δ y has type Δ (D x) convertible to E (D x) → s, giving the call to F an argument of type s. Using F:s → s yields H of type Πx:U.σ x Δ → E x → s convertible to J Δ. Finally S C has type convertible to E Ω by the second equation. Consequently M has type s. Every conversion here is between formed triples by the same calculations in the indicated scopes, including the instances of open products. For example the last application uses the displayed product E Ω → s. No conversion by equality of just one entry is involved.

### What the actual head sees

For precision one can check the paths without asserting literal equality of field annotations chosen at different times. Mark the operational part by the following raw syntax. Here superscripts range over 0,1,2. Stars denote arbitrary ordinary terms, not necessarily identical at different occurrences. Retain their binding scopes. A pair has the actual form λR:e.λk:(L → M → R).k a b, with the two fields as indicated, weakened. For a marked entry p write π₁ p, π₂ p for the two projections of test one with arbitrary well-scoped type annotations and type argument.

    xⁱ             = xᵢ
    (λx.m)ⁱ        = ⟨λx₀:*.λx₁:*.λx₂:*.mⁱ, *⟩                  i = 1,2
    (f a)ⁱ         = (π₁ fⁱ) a⁰ a¹ a²                            i = 1,2
    (Πx:A.B)¹      = ⟨*, j (π₂ A¹) (λd:e.π₂ A²)⟩
    (Πx:A.B)²      = ⟨*, g (π₂ A¹) (λd:e.π₂ A²)⟩ .

The sort has its two pairs as in test one. For 0 use ordinary syntax unchanged apart from names with subscript 0. A realization of this description can fill all unused fields and annotations independently. The actual typed entries are realizations. Any simultaneous substitution of realized triples for the three corresponding variables produces realizations for the substituted syntax. For induction lift at a translated abstraction under all three fresh variables, at a zeroth abstraction under the single zeroth variable, and in the product's second field under the unused d. For zeroth entries use zeroth terms depending only on zeroth variables. The independent fields need no condition beyond being well scoped.

If an original application of a lambda takes a head step then every realization at either index 1 or 2 reduces by head steps to a realization of that index of the new expression. Project the first field, giving the three lambdas. Apply them using the three supplied operands, without evaluating any operand. The substitution property applies. This lifts to a source step under trailing applications since a first projection evaluates its own operator at the head. It also lifts under a final second projection. In the last case at a source product Πx:A.B the second projection next consumes the pair and exposes exactly

    j (π₂ A¹) (λd:e.π₂ A²)       or       g (π₂ A¹) (λd:e.π₂ A²)

respectively, with no computation in either operand. The selectors discard all extra annotation arguments by their displayed reductions. No typing of a modified realization is inferred.

Use this observation on the raw C018 expressions above, with C₀ = C, H₀ = H and

    Cᵢ₊₁ = S Cᵢ         Hᵢ₊₁ = Hᵢ⁺         Mᵢ = Cᵢ Δ Hᵢ Cᵢ₊₁ .

The original Cᵢ p h head computes to h Ω h⁺ since the extra steps change p only. The original Hᵢ x y c head computes to F (c Δ y (S c)) since the extra steps change x only. Thus Mᵢ head computes to Πz:Mᵢ₊₁.s. This last s denotes the original sort before taking its three entries. No evaluation of a lambda body occurs before it receives its operand.

Start with T₀ = T(M) and b₀ = b(M) from the typed calculation. The observation proves the first line of the result recursively, taking the **actual** two operands after g each time. The first operand is a second projection from an entry 1 of Mᵢ₊₁, and the suspended body a second projection from its entry 2. The same calculation at the type gives the j observation. To justify ordinary typing at every stage, proceed along the g path by subject reduction and application generation. Each new T has sort e, and each new b has that type by lambda inversion and ordinary conversion, removing the unused d by substitution of e. Thus Tᵢ converts to j Tᵢ₊₁ (λd:e.bᵢ₊₁) by variable generation and product injectivity. Projection at the neutral j head compares both entries to the type path as claimed. This proof never identifies two different arbitrary fillings of a projection annotation on the strength of their erased computations.

## Fourth test. A sequence with R proofs at every stage

The observation really can continue in the presence of finite R proofs. We give a modified single initial term. No R subject reduction is assumed, even for the computation leading to the first g.

Use the original R-valid context j,g. In this test say a term has a sorted assignment at A if it has some R assignment V ≡ A and V itself has R sort e. This is the notion called a pair in the [path test](2026-12-15-supplying-an-argument-last.md#fifth-test-ask-for-a-sorted-assignment-before-a-supply), unrelated to the Church pairs of the preceding constructions.

### Which head steps preserve enough information?

Recall J of that test with empty fixed prefix. Follow paths through the function of an application and the body of an abstraction, branching into new paths at side arguments, binder domains and product bodies. At each path end, including the root, require a sorted assignment after any simultaneous ordinary supply by terms with sorted assignments at the successive declarations in an R-valid target. J⁻ drops just the root requirement.

We use three facts, with precisely this scope of the maps.

1. The [full expansion](2026-12-15-supplying-an-argument-last.md#preparing-the-declarations-and-the-term) of an ordinary term has J. It inserts (λv:D°.v) x at variable uses x, with D° the already fully expanded declaration. This applies in the original ordinary context, taking its variables to be replaceable. Expanded declarations convert to the original ones, so they give the same class of allowed maps.
2. A head step carries J⁻ to J⁻. At the contracted application the argument has J. Substitute it into the open body with J⁻, using composition of the allowed maps at old path ends and the argument's own tests at the new ones. Restore the trailing arguments. Only the path with the omitted root test has changed at its outer end.
3. At g T L with J⁻ both T and L have J, as arguments. At L = λd:e.b with J the body has J⁻ in the enlarged context. Indeed proper path ends of the body are still tested. This conclusion does not require the same tests at the whole body in advance.

### Keeping the value observation literal

Expand the b₀ from test three once, including all annotations used in making the term. Its new head calculation still gives a sequence

    aᵢ ⇝ g Wᵢ₊₁ (λd:e.aᵢ₊₁) .

It is important here that the lambda has no extra identity around it when it is observed. To verify that, in the operational calculation of test three mark the applications

    g X (λd:e.c)

introduced at **index 2**, that is, the value at a product. Treat each such occurrence as a constructor with fields X,c until it is observed, with its fixed variable g reserved. Substitution and weakening act on these fields. The head simulation above reaches this marked constructor at every stage. Indeed at a product the second selector returns just that field. At an application or lambda simulation it is only copied or discarded, never inspected. Equivalently run the substitution proof with a new inert symbol for the displayed constructor and inspect its second field for the subsequent observation.

With these marks, the full expansion has extra identity calls at ordinary variable uses, and the fixed g of an emitted constructor may itself have such a call. It has no extra application around the displayed lambda, and its annotation e stays e. Its fresh d is still unused, including in the inserted annotations, since all variables used in c come from before the unused binder or are bound internally with the same property of their domains. Treat each extra call as a node with erasure its argument, ignoring the inserted annotation. Head simulation through these nodes follows by induction on any finite original head path. Remove finitely many such calls along the current operator spine to expose each next beta step, then substitute. Erasure commutes with substitution, with the marked constructors still intact. A wrapped copy of a whole constructor can be unwrapped in the same way. On reaching the marked constructor remove the extra call at g as well. Neither operand is evaluated. The new c erases to the child in the original marked calculation. This gives the asserted induction at every depth. There is no claim here that expanding variable uses preserves the lambda shape of an operand supplied by an arbitrary variable.

### Actual typings

The first term a₀ has J, so it has a sorted assignment in j,g. The identity map into that R-valid context is allowed. At each stage J⁻ gives J for both operands by facts 2–3. Thus Wᵢ₊₁ has R sort e by ordinary generation, uniqueness and reducing an assignment convertible to e. The suspended lambda has a sorted R assignment at e → Wᵢ₊₁. By R inversion at its introduction the body aᵢ₊₁ has an R assignment with an R sorting in the extension by d:e. Substitute e for d in those proofs. This leaves the subject unchanged and retains an assignment convertible to Wᵢ₊₁ by ordinary generation. Fact 3 also passes J⁻ into the body. One may simply keep the growing telescope of unused d's for the path argument, discharging them all in order when recording each actual proof.

Moreover the exposed call has **exact** R assignment j Wᵢ₊₁ (λd:e.aᵢ₊₁) with an R sorting. Apply g at the first argument. Join just the next domain with the R assignment of the lambda, keeping the codomain unchanged. The same domain join at j gives the sort. These are actual R proofs at each finite stage with no bound on the number of calls. In particular even lambda suspensions need not be a negative test. This argument does not transfer the proofs from the expanded sequence back to the unexpanded subjects of test three.


## Fifth test. Which assignment can a projection retain?

The observation of test three has a genuine delay. In test three, shortly before the displayed g head, the final second selector gives a term

    I(Rᵢ) vᵢ            where I(R) = λz:R.z
    vᵢ = g Tᵢ₊₁ (λd:e.bᵢ₊₁) .

Here Rᵢ is the second annotation of the selector after the first selector input, well scoped and convertible to Tᵢ. Indeed the projection is t R (λx:L.λy:M.y). Its operator exposes a pair with the second field vᵢ by test three. After projecting, the selector receives the first field, leaving the indicated identity. Ordinary generation and product injectivity give the comparison with the assignment Tᵢ at the root of this identity application: the identity product uses the declared type in the body up to conversion. The precise raw Rᵢ need not be compared syntactically to an earlier projection type.

In this unexpanded syntax a reduct of that application **retaining the root** has an R typing exactly when Rᵢ has an R-sorted reduct R′ and vᵢ has an R-typable reduct v′, where the statement is existential on both sides. More precisely, given these two reducts, I(R′) v′ has exact R type R′. Form the identity at R′ → R′. Ordinary uniqueness and subject reduction imply the assignment of v′ converts to R′. Join only the domain, keeping the codomain untouched. Conversely before root contraction the two reducts are still present, and generation requires both proofs. This observation contributed by independent review makes no claim after the root is consumed. An R sorting at a convertible expression then would not imply an R sorting at any particular join.

Consequently an argument forcing all assignments to retain a new suspension, as in the [proposed negative criterion](2026-12-15-typing-both-components-of-a-call.md#first-test-what-the-given-type-records), must also account for every such R′ whenever v′ is obtainable. The variable head seen **after** the projection cannot force the earlier choice.

## Sixth test. Changing the product to a wrapped call

A direct alternative, independently tried in review, illustrates the additional difficulty of the [two-branch test](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation). In ★ use

    Pack = ΠR:e.(ΠX:e.ΠB:e.(X → e → B) → R) → R
    pack X B u = λR:e.λk:(ΠX:e.ΠB:e.(X → e → B) → R).k X B u
    K(X,B,u) = Πk:((X → B) → e).k (λh:X.(u h) e)
    new(X,B,u) = pack (e → K(X,B,u)) K(X,B,u) I(e → K(X,B,u)) .

These are ordinary when X,B:e and u:X → e → B. An ordinary operator on Pack is

    L p = p Pack (λX:e.λB:e.λu:(X → e → B).new(X,B,u)) .

On a finite nest above an actual package this passes an identity and its annotation unchanged to the next calculation. But if a computation returns L of the next computation at every stage, reaching even the first package by head evaluation would require reaching the next first. Concretely each original call is now at Pack, using the C018 calculation with Δ x = E x → Pack and step L. Each displayed action at the head leaves the next call as operator with two extra pending arguments. Iteration gives an infinite head run. The C018 typing uses unchanged U, J, E, Ω and the new Δ, with H returning Pack at its last input. In particular there is no ordinary typing obstruction to this failed strict evaluation.

One can put the computation under the initial product, for instance by taking B(p) to be the elimination of p at e returning K and taking X(p) = e → B(p). This makes I(X(p)) available immediately. The first product of X(p) then has an application as its literal codomain. To execute the elimination first instead, let X′(p) be the elimination returning e → K. At a variable p, X′(p) is neutral, so it cannot convert to e → B(p) and I(X′(p)) cannot be given the required return type in that open construction. This is a failure of the two indicated recipes only. The next question is whether the separate dependent data of tests one and two allow a different way of obtaining the identity **before** the first product while carrying its application typing.

## Kernel check of the value observations

At local base `873dde3849139e82ba08aae223ee3d748ec18f69`, in `formal`, Lean 4.33.1 with one thread, the following input to `lake env lean --stdin` passed. The reports for allStages, everyDepth and raw list only propext and Quot.sound. The source stage argument adapts [TwinTest](../formal/FrontierResearch/TwinTest.lean) using the single domain in test three.

Mark is the raw realization condition on entry 2 alone. Its g is an arbitrary term shifted by three under a translated lambda, and its variable i is the most recent of the corresponding triple, at index 3i. All type annotations, the zeroth and first application operands, the unused half of each pair and even the first operand emitted at g are unconstrained. Value additionally takes the second projection. The second argument supplied to g is a literal lambda with the next projected call weakened under it. The theorem everyDepth covers **every** realization of these value projections, without fuel. The existence statement raw is a raw nonemptiness control with arbitrary fillers. The connection of the ordinary typed syntax to Mark, the ordinary typing, the type-entry computation and the argument about R in test four are informal. In particular raw is not a proof that arbitrary fillers are typable.

```lean
import FrontierResearch.TwinStream
import FrontierResearch.Loop
namespace FrontierResearch.Carry
open Tm Loop TwinStream WeakHead

abbrev w (t : Term) := t.ren Nat.succ
abbrev w3 (t : Term) := w (w (w t))
def box (A x y : Term) :=
  lam s (lam A (app (app (var 0) (w (w x))) (w (w y))))
def sel (b : Bool) (p R L M : Term) :=
  app (app p R) (lam L (lam M (var (if b then 1 else 0))))
def emit (g X p : Term) := app (app g X) (lam s (w p))
def triple (f x y z : Term) := app (app (app f x) y) z
def ix (i : Nat) := 3 * i

inductive Mark : Term → Term → Term → Prop where
  | atVar (i : Nat) : Mark g (var i) (var (ix i))
  | atSort : Mark g s t
  | atPi {A B L h X R D E : Term} : Mark g A a →
       Mark g (pi A B) (box L h (emit g X (sel false a R D E)))
  | atLam {A L X Y Z h : Term} : Mark (w3 g) b t →
       Mark g (lam A b) (box L (lam X (lam Y (lam Z t))) h)
  | atApp {R D E p q : Term} : Mark g f u → Mark g a v →
       Mark g (app f a) (triple (sel true u R D E) p q v)

variable {g t u v a f b m n x y : Term}
theorem existsMark (g m : Term) : ∃ t, Mark g m t := by
  induction m generalizing g with
  | var i => exact ⟨_,.atVar i⟩
  | sort v => cases v; exact ⟨s,.atSort⟩
  | pi _ _ i _ =>
    obtain ⟨_,e⟩ := i g
    exact ⟨_,.atPi (L:=s) (h:=s) (X:=s) (R:=s) (D:=s) (E:=s) e⟩
  | lam _ _ _ i =>
    obtain ⟨_,e⟩ := i (w3 g)
    exact ⟨_,.atLam (L:=s) (X:=s) (Y:=s) (Z:=s) (h:=s) e⟩
  | app _ _ i j =>
    obtain ⟨_,e⟩ := i g
    obtain ⟨_,r⟩ := j g
    exact ⟨_,.atApp (R:=s) (D:=s) (E:=s) (p:=s) (q:=s) e r⟩

theorem rwk (t : Term) (ρ : Nat → Nat) :
    (w t).ren (under ρ) = w (t.ren ρ) := by
  simp only [w, ren_ren]; rfl

theorem rbox (A x y : Term) (ρ : Nat → Nat) :
    (box A x y).ren ρ = box (A.ren (under ρ)) (x.ren ρ) (y.ren ρ) := by
  simp only [box,ren,rwk,s]; rfl
theorem remit (x p g : Term) (ρ : Nat → Nat) :
    (emit g x p).ren ρ = emit (g.ren ρ) (x.ren ρ) (p.ren ρ) := by
  simp only [emit,ren,rwk,s]
theorem Mark.change (r : Mark g m t) (ρ τ : Nat → Nat)
    (o : ∀ i, τ (ix i) = ix (ρ i)) :
    Mark (g.ren τ) (m.ren ρ) (t.ren τ) := by
  induction r generalizing ρ τ with
  | atVar i => rw [ren,ren,o]; exact .atVar _
  | atSort => exact .atSort
  | atPi _ i =>
    rw [rbox,remit]
    exact .atPi (i ρ τ o)
  | atApp _ _ i j => exact .atApp (i ρ τ o) (j ρ τ o)
  | atLam _ i =>
    rw [rbox]
    apply Mark.atLam
    have z := i (under ρ) (under (under (under τ))) (by
      intro j; cases j with
      | zero => rfl
      | succ j => change τ (ix j) + 3 = ix (ρ j) + 3; rw [o])
    simp only [w3,rwk] at z
    exact z

theorem Mark.replace (r : Mark g m t) (σ τ : Nat → Term)
    (o : ∀ i, Mark (g.sub τ) (σ i) (τ (ix i))) :
    Mark (g.sub τ) (m.sub σ) (t.sub τ) := by
  induction r generalizing σ τ with
  | atVar i => exact o i
  | atSort => exact .atSort
  | atPi _ i =>
    simp only [box, emit, sel, sub, w, sub_ren_succ, s]
    exact .atPi (i σ τ o)
  | atApp _ _ i j => exact .atApp (i σ τ o) (j σ τ o)
  | atLam _ i =>
    simp only [box, sub, w, sub_ren_succ, s]
    apply Mark.atLam
    have z := i (lift σ) (lift (lift (lift τ))) (by
      simp only [w3,w,sub_ren_succ]
      intro j; cases j with
      | zero => exact .atVar 0
      | succ j =>
        have h := (o j).change Nat.succ (fun k => k+3) (fun _ => rfl)
        rw [show ix (j+1) = ix j + 3 from rfl]
        simp only [lift,ren_ren]
        exact h)
    simp only [w3,w,sub_ren_succ] at z
    exact z

theorem takeBox (c : Bool) (A x y R L M : Term) :
    Head (sel c (box A x y) R L M) (if c then x else y) := by
  let k := lam L (lam M (var (S:=Unit) (if c then 1 else 0)))
  refine .cons (.left .root) (.cons .root ?_)
  change Head (app (app k (((w (w x)).sub (lift (single R))).inst k))
    (((w (w y)).sub (lift (single R))).inst k)) _
  simp only [w,sub_ren_succ,inst_ren_succ]
  change Head (app (app k ((w x).inst R)) ((w y).inst R)) _
  rw [inst_ren_succ,inst_ren_succ]
  cases c <;> refine .cons (.left .root) (.cons .root ?_)
  · exact .nil
  · change Head ((w x).inst y) x; rw [inst_ren_succ]; exact .nil

theorem threeInst (r : Mark (w3 g) b t) (q : Mark g a v) (x y : Term) :
    Mark g (b.inst a) (((t.sub (lift (lift (single x)))).sub (lift (single y))).inst v) := by
  let τ := fun i => ((lift (lift (single x)) i).sub (lift (single y))).inst v
  have normal : (w3 g).sub τ = g := by
    simp only [w3,w,sub_ren]
    exact sub_id g
  have o : ∀ i, Mark ((w3 g).sub τ) (single a i) (τ (ix i)) := by
    rw [normal]
    intro i
    cases i with
    | zero => exact q
    | succ i => exact .atVar i
  have h := r.replace (single a) τ o
  rw [normal] at h
  unfold inst
  rw [sub_sub _ _ (lift (single y)),sub_sub]
  exact h

theorem simStep (r : Mark g m t) (p : Step m n) : ∃ u, Head t u ∧ Mark g n u := by
  induction p generalizing t with
  | root =>
    cases r with
    | @atApp _ _ _ _ _ R D E p q f a =>
      cases f with
      | @atLam _ _ _ _ L _ _ _ h k =>
        refine ⟨_,?_, threeInst k a p q⟩
        exact ((((takeBox true L _ h R D E).left p).left q).left _).trans
          (.cons (.left (.left .root)) (.cons (.left .root) (.cons .root .nil)))
  | left _ i =>
    cases r with
    | @atApp _ _ _ _ v R D E p q f a =>
      obtain ⟨u,h,e⟩ := i f
      refine ⟨triple (sel true u R D E) p q v,?_,.atApp e a⟩
      exact ((((h.left _).left _).left _).left _).left _

def Value (g m b : Term) :=
  ∃ t R D E, Mark g m t ∧ b = sel false t R D E

theorem simHead (r : Mark g m t) (p : Head m n) : ∃ u, Head t u ∧ Mark g n u := by
  induction p generalizing t with
  | nil => exact ⟨_,.nil,r⟩
  | cons s _ i =>
    obtain ⟨_,h,d⟩ := simStep r s
    obtain ⟨_,q,e⟩ := i d
    exact ⟨_,h.trans q,e⟩

theorem observe (v : Value g m b) (p : Head m (pi a n)) :
    ∃ X c, Head b (emit g X c) ∧ Value g a c := by
  obtain ⟨t,R,D,E,d,rfl⟩ := v
  obtain ⟨u,h,e⟩ := simHead d p
  cases e with
  | @atPi _ a _ _ L y X R' D' E' r =>
    refine ⟨X, sel false a R' D' E', ?_, a, R', D', E', r, rfl⟩
    exact ((h.left R).left _).trans (takeBox false L y _ R D E)

def cseq : Nat → Term
  | 0 => lemmaH
  | i+1 => step (cseq i)
def hseq : Nat → Term
  | 0 => lam U (lam (app (sigma (var 0)) delta)
      (lam (diag (var 1)) (app (lam s (pi (var 0) s)) (call (var 0) (var 1)))))
  | i+1 => plus (hseq i)
def stage (i : Nat) := call (cseq i) (hseq i)

theorem leftCall (i : Nat) (p h : Term) :
    Head (app (app (cseq i) p) h) (app (app h omega) (plus h)) := by
  induction i generalizing p with
  | zero => exact .cons (.left .root) (.cons .root .nil)
  | succ i ih =>
    refine .cons (.left .root) ?_
    change Head (app (app (((cseq i).ren Nat.succ).inst p) _) h) _
    rw [inst_ren_succ]
    exact ih _

theorem rightCall (i : Nat) (x y c : Term) :
    Head (triple (hseq i) x y c) (pi (call c y) s) := by
  induction i generalizing x with
  | zero =>
    refine .cons (.left (.left .root)) (.cons (.left .root) (.cons .root (.cons .root ?_)))
    change Head (pi (triple c delta ((y.ren Nat.succ).inst c) (step c)) s) _
    rw [inst_ren_succ]; exact .nil
  | succ i ih =>
    refine .cons (.left (.left .root)) ?_
    change Head (triple (((hseq i).ren Nat.succ).inst x) _ y c) _
    rw [inst_ren_succ]
    exact ih _

theorem allStages {i : Nat} (r : Value g (stage i) b) :
    ∃ X c, Head b (emit g X c) ∧ Value g (stage (i+1)) c := by
  apply observe (n := s) r
  exact ((leftCall i delta (hseq i)).left (step (cseq i))).trans
    (rightCall i omega (plus (hseq i)) (step (cseq i)))

def passes (g : Term) : Nat → Term → Prop
  | 0, _ => True
  | k+1, b => ∃ X c, Head b (emit g X c) ∧ passes g k c

theorem everyDepth {i : Nat} (r : Value g (stage i) b) (k : Nat) :
    passes g k b := by
  induction k generalizing i b with
  | zero => trivial
  | succ k ih =>
    obtain ⟨X,c,h,t⟩ := allStages r
    exact ⟨X,c,h,ih t⟩

theorem raw (g : Term) : ∃ b, Value g (stage 0) b ∧ ∀ k, passes g k b := by
  obtain ⟨t,d⟩ := existsMark g (stage 0)
  have h : Value g (stage 0) (sel false t s s s) := ⟨t,s,s,s,d,rfl⟩
  exact ⟨_,h,everyDepth h⟩

#print axioms allStages
#print axioms everyDepth
#print axioms raw
end FrontierResearch.Carry
```

## Outcome

The first question about the dependent sequence in [the preceding note](2026-12-15-typing-both-components-of-a-call.md) has a positive answer. There is an ordinarily typed input sustaining these g calls, even with both actual data available through the computation. The proof uses a dependent list of two ordinary pairs and does not require the projection ruled out there. Independent review checked the typed operations, the specific conversions, the marked head calculation, the unbounded induction and the R proof for the expanded sequence. A separate analysis supplied the selector and strict evaluation controls. Only the raw value simulation shown above is kernel checked here.

**Historical EP remains open**. The [printed direction](../research/claims/C001.md) is refuted separately. Neither an infinite series of mandatory introductions in actual R proofs nor a finite escape from the original two-branch test has been obtained. In test four there are actual finite R proofs at every stage of one modified sequence. The [paired-binder countertest](2026-12-14-head-test-limit.md) still precludes requiring a visible two-branch display in all lost judgments. To settle the original [normal supply](../research/claims/C089.md), a proof must accommodate the entire dependent suffix and the actual choices of assigned types before head reduction.
