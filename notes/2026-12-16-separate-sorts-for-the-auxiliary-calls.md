# Separate sorts for the auxiliary calls

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7755153395) · [Problem](../research/problem.md)

## Plan

The [previous count](2026-12-16-reusing-a-reduct-of-a-recorded-assignment.md#fourth-test-count-a-shared-application-just-once) failed to decrease at a duplicating call even when the surviving lambda merely took a dummy argument. Give each abstraction in the compiler its own dummy sort. Try to charge every activation to the supplying application, including when the entire auxiliary function is shared inside its input. First check repeated abstraction on dependent types with arbitrary sort rules. Then test all heads, including auxiliary projections and a genuine old lambda repeated in its own call. No bound on head steps. Pivot after at most eight failed attempts. The argument is informal except for the indicated kernel checks.

## First test. Keep all dummy sorts fresh

Begin with any old finite specification. For each old sort lacking an axiom add an axiom to a fresh h, with h:h. Use fresh eᵢ:eᵢ for positive integers i. Give old sorts and h level 0 and eᵢ level i. Keep the old product rules. On a pair of input sorts of maximum level i > 0 add just the product rule with output eᵢ. No other entries. In particular no rule with first input old and second input h. Only finitely many indices are needed in any one compilation. We can use all of them at once.

The [reflection argument](2026-12-15-applicative-generators.md#first-test-allow-an-input-for-every-sort) is unchanged. In a clean context on a clean subject, R reflects to the old specification, with assignment clean or an old literal top sort. Clean excludes the new sorts and old top sorts. In particular at introduction the old domain sort would have to combine with h if the body assignment were an old top sort. Every old ordinary subject is clean, as are old ordinary contexts. Hence starting with a [whole cone of missed sortings](../research/claims/C081.md) in an old finite table gives such a loss of R answers in this extension at the original literal sort. Use [finite support](../research/claims/C024.md) to start from universal failure.

In this table every axiom and every product rule has output level at least each input level. For a term T ordinarily sorted at level k, the following comparisons imply i ≤ k, even in an arbitrary nonfunctional table with these inequalities.

    T ≡ eᵢ       T ≡ Πx:eᵢ.B       T ≡ Πx:A.Πd:eᵢ.B .

Join the comparison, use ordinary subject reduction, and invert the literal sort and each enclosing product formation. Thus the bound detects an index in the **type itself**, not in an arbitrary subterm of it. The proof does not use that T has a unique sort.

### Kernel check of the three bounds

Here is the entire stdin test of this point for arbitrary levels. All three axiom reports are propext and Quot.sound.

```lean
import FrontierResearch.Uniqueness
namespace FrontierResearch.Dummy
open Tm Uniqueness
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {A B T : Tm S} {p s : S} {level : S → Nat}

structure Bounds (P : Spec S) (level : S → Nat) : Prop where
  ax : ∀ {p q}, P.ax p q → level p ≤ level q
  rule : ∀ {p q r}, P.rule p q r →
    level p ≤ level r ∧ level q ≤ level r

theorem literal (b : Bounds P level) (h : D P Γ T (sort s))
    (v : Conv T (sort p)) : level p ≤ level s := by
  obtain ⟨_, r, t⟩ := v.join
  rw [t.fromSort] at r
  cases view (Subject.reduction h r) with
  | ax a c => exact sortEq c ▸ b.ax a

theorem first (b : Bounds P level) (h : D P Γ T (sort s))
    (v : Conv T (pi (sort p) B)) : level p ≤ level s := by
  obtain ⟨_, r, t⟩ := v.join
  obtain ⟨_, _, rfl, d, _⟩ := t.pi_inv
  cases view (Subject.reduction h r) with
  | prod u _ rule c =>
    exact sortEq c ▸ Nat.le_trans (literal b u (.symm (.red d))) (b.rule rule).1

theorem second (b : Bounds P level) (h : D P Γ T (sort s))
    (v : Conv T (pi A (pi (sort p) B))) : level p ≤ level s := by
  obtain ⟨_, r, t⟩ := v.join
  obtain ⟨_, _, rfl, _, c⟩ := t.pi_inv
  cases view (Subject.reduction h r) with
  | prod _ u rule k =>
    exact sortEq k ▸ Nat.le_trans (first b u (.symm (.red c))) (b.rule rule).2

#print axioms literal
#print axioms first
#print axioms second
end FrontierResearch.Dummy
```

## Second test. Compile the old derivation

Write ⟦A⟧ᵢB for Πx:A.eᵢ → B with x available in B. Every such type forms if A and B have the requisite ordinary sortings. The sort is given by the maximum rule. In particular its level can exceed i.

Use the [data of the applicative translation](2026-12-15-applicative-generators.md#second-test-what-one-application-needs), with the following changes. At an application at Πy:C.D using (q,r,s), with C:q and D:r, keep the side data

    c : eα → q                  v : Πy:C.eβ → r
    c eα ≡ C                    v y eβ ≡ D .

The positive indices α,β can be independent. The additional two trees have data of their own. As before they do not occur in the application itself. A literal sort or a specified labelled leaf starts at the chosen assignment. A variable starts at its declaration. Ordinary conversion of assignments is allowed.

Here are the templates, with initial binders shown by their parameter names and applications written left to right. They are closed normal terms with designated closed normal R typings. The output after each application to all displayed arguments is given by contraction. The choice of an axiom for each sort parameter is part of a label. For the old level-zero inputs choose level-zero axioms.

    I A x dᵢ       = x
    K A B b x dᵢ   = b
    P C V          = Πy:C.V y eⱼ
    L C V b y      = b y eₘ .

For I,K use A:p, p old, B:q for any q, b:B, x:A, dᵢ:eᵢ, with i above the levels of the parameter sorts. For P,L use an **old** rule (q,r,s), C:q, V:⟦C⟧ⱼr, b:⟦C⟧ₘ(V y eⱼ), y:C and m > j for L. P returns s, while L after b has type Πy:C.V y eⱼ. The genuine product uses (q,r,s). Formations over V and over b are possible by the maximum rule. The outer products on C are then possible too. As in the original templates, using y as the bound name in ⟦C⟧ is understood.

For S take p old and **any** rule (q,r,s), including one using fresh sorts. Choose positive indices

    max(level q, level r, level s, α, β) < j < k < l < m < i .

Use these domains and abbreviations.

    A:p
    c:⟦A⟧ⱼ(eα → q)                   Cₓ = c x eⱼ eα
    v:⟦A⟧ₖ(Πy:Cₓ.eβ → r)             Dₓ(y) = v x eₖ y eβ
    f:⟦A⟧ₗ(Πy:Cₓ.Dₓ(y))
    g:⟦A⟧ₘ Cₓ
    x:A, dᵢ:eᵢ

    S A c v f g x dᵢ = f x eₗ (g x eₘ)
    S A c v f g : ⟦A⟧ᵢ(Dₓ(g x eₘ)) .

The open Cₓ and Dₓ(y) have R sorts q,r by exact applications of variables. The inner product in the domain of f uses the selected rule. The terminal body has the displayed return exactly. The trailing dummy and all earlier binders form by the maximum rule. There is no requirement on how many sorts another proof could give these expressions.

### Repeated abstraction

Use the same prefix lengths 1,3,2,3,5 as in the [finite projection construction](2026-12-15-applicative-generators.md#fourth-test-closing-the-stock-without-an-infinite-tower). For a domain Cᵤ at position u and the whole remainder Tᵤ after u, use the preceding binders through u−1 followed by d:e₁ to return Cᵤ, and the binders through u followed by d:e₁ to return Tᵤ. Assign **both** projections length u−1 and iterate. If the returned field has sort z, the new arrow e₁ → z may have level higher than 1. It always has positive level, so preceding binders can be added. Include the type leaves with the chosen sortings. The prefix lemma works verbatim with both side indices 1 at each step. In particular the second projection itself still takes the uth parameter before the dummy, and its recorded prefix ends before that parameter.

In the [abstraction induction](2026-12-15-applicative-generators.md#fifth-test-abstraction-repeated-at-arbitrary-depth), abstract x:A at an old p. For input data t:T and any specified finite bound, produce b:⟦A⟧ᵢT with data, i larger than the bound and b x eᵢ ↠ t. At leaves use I or K at a sufficiently large i. The second sort of K must be unrestricted even when the first is old. Use the supplied applicative representations of A and of the earlier variable types, and type leaves for the closed constants. At conversion raise the bound if needed and convert the return under x,dᵢ. At application abstract the four premises c,v,f,a **in that order**, each above all the previous output indices and the other displayed lower bounds for S. Call the results c′,v′,f′,g′. Choose i larger again and form S A′ c′ v′ f′ g′ by the prefix lemma, with A′ ↠ A. Then

    c′ x eⱼ eα ↠ c eα ≡ C
    v′ x eₖ y eβ ↠ v y eβ ≡ D
    g′ x eₘ ↠ a .

Thus all the domains match by ordinary conversion in order, including the domain of y, and the output converts to ⟦A⟧ᵢ(D[a/y]). Application to x,eᵢ reduces to the original f a. All recursive calls are on proper data, not on the output of a previous call. Each bound is finite.

Finally carry out the [old derivation translation](2026-12-15-applicative-generators.md#sixth-test-translate-every-ordinary-term) with explicit formation data chosen **before** extending the old table. Products use P, and introductions first abstract the codomain at j, then the body at m > j and use L. At an application abstract the return at any large index. For the domain witness use the third domain projection of K, applied to **C′ twice**, where C′:q is the translation of C:q. Choose the first and second parameter sorts both q. The result has type e₁ → q and returns C′ on e₁. This corrects the tempting use of a fresh sort for K's first parameter, forbidden here. All variables abstracted by this translation come from old formations, even when we recurse on auxiliary data. As before the context data are obtained by the same construction in the shorter prefixes. This gives an applicative tree reducing to the original subject at the original assignment.

## Third test. A minimum cannot start with an auxiliary call

Forget the side data at applications. Use exactly the [labelled trees, ordinary classes and H replies](2026-12-16-reusing-a-reduct-of-a-recorded-assignment.md#second-test-a-uniform-source-of-recorded-assignments) there, with the present stock. Thus H(t,T) means that below every reduct of t there is a further reduct with an R assignment reducing from T. All contexts are R-valid and their lengths are arbitrary. Every tree has an immediate R answer, which need not persist. Conversion of the term and assignment preserves H.

Each distinct labelled application u z in a tree, **including the root**, receives a number. An application with a variable at the head of its spine receives zero. Otherwise take the maximum of 0 and the following applicable values. Use the ordinary assignment classes of z and u z in that tree.

| Comparison up to conversion | Value |
| --- | --- |
| Assignment of z is eᵢ | 2i |
| Assignment of u z is Πd:eᵢ.B | 2i |
| Assignment of z is Πx:A.Πd:eᵢ.B | 2i + 1 |

These maxima exist by the first test and correctness of types. There is no decision procedure assumed. Count how many **distinct** applications receive each positive value. Compare these finite multisets from the greatest value down, less at the first difference being smaller. This is well founded by the ordinal sum of the corresponding powers of ω in descending order with finite coefficients. Break ties by the total number of nonsort nonvariable leaves with multiplicity, then by ordinary tree size. By the second test, if universal EP fails then in some fixed extension a minimum H failure exists. Conversely any such failure refutes universal EP by ordinary subject reduction.

Every strict subtree has a smaller measure. When a substitution of convertible trees changes some applications, equal labelled ancestors must be treated alike to avoid losing sharing. A uniform replacement maps each such ancestor to just one new node. Its assignment and that of its operand are convertible to the old ones by ordinary substitution into products and product injectivity. A variable at the head of a spine remains one. Therefore unchanged or mapped ancestors never cost more. This comparison also holds under weakening. New internal applications must be paid for separately.

Use the [prefix calculation](2026-12-16-reusing-a-reduct-of-a-recorded-assignment.md#prefixes-and-auxiliary-projections) with the present indices. At any remaining binder repair the domain first. Work in the resulting extension with a fresh variable. For a surviving lambda obtain the body reply at some U below the recorded return B, then request **U** in the H test of B at its formation sort. It supplies a sorted reduct of U, as required for introduction. Compare costs separately in each test, even in the two fields of a product. The same nonfunctional rule is retained.

### Explicit costs

Here are the possible new calls. Bounds are per new application, ignoring roots of already supplied operands which were counted earlier.

* Supplying V at P or L loses a node of value at least 2j+1 when it is the last parameter. In V y eⱼ the new values are at most 2j, since y:C has an old-sorted assignment, and the answer r is an old literal sort. At L with b supplied the corresponding node for b has value at least 2m+1. Both b y eₘ and V y eⱼ cost at most 2m per new node. This remains true with an actual argument in place of y. The first test applies to the ordinary type V y eⱼ of b y eₘ, which has old sort r.
* At S the applications supplying c,v,f,g have values at least 2j+1, 2k+1, 2l+1, 2m+1 respectively. In c x eⱼ eα, v x eₖ y eβ, f x eₗ and g x eₘ the respective upper bounds per new node are 2j, 2k, 2l, 2m. For example v x has next domain eₖ and x:A has old-sorted assignment. The application v x eₖ supplies eₖ and returns a product of sort level below j. The next operand y has type Cₓ of sort q, also below j, and the last dummy is at β below j. This applies equally when y is g x eₘ. At the last application of f x eₗ (g x eₘ) the operand and result types have sorts q,r below j. Thus even a possible odd value there is below 2j.
* In prefix tests with missing parameters the missing functions are fresh variables. Their calls cost zero. In particular a yet unsupplied g of high index contributes **nothing** inside f x eₗ (g x eₘ). This is why variable-headed applications were left free. The active supplied parameters are in increasing order of index. Removing the last supplied one pays for all new applications in any one comparison. This argument is used while x is still a variable. If no indexed function has been supplied there is no new positive cost, and the head leaf is lost.
* The direct projections use the same prefix domains. A remainder can include Cₓ, Dₓ(y), Dₓ(g x eₘ) or the return at V, but never the applied body of L or S. The last possible parameter supplied before the dummy is b or g respectively, and the corresponding new applications satisfy exactly the bounds above. Any final dummy is discarded. Projecting again uses a shorter prefix followed by a dummy arrow to a sort. This proves the same bounds inductively for the remaining projections. No projection with its full list can take further operands since it returns a term assigned a literal sort.

These checks deal with P, all prefixes through L C V b and S A c v f g, and the projections. Leaves need no work. A variable-headed spine is repaired by joining at each application, since it cannot expose a lambda. I and K use only individual parameters and sorts when partially applied. When saturated replace every occurrence of the same labelled consumed prefix simultaneously, including any in trailing operands. The selected parameter reappears without new internal applications. No value increases, and in a tie the nonsort nonvariable leaf count decreases.

At S A c v f g a, the application to a receives at least 2i by its next domain. It is the root. The surviving dummy lambda needs just the two trees

    f a eₗ (g a eₘ)        v a eₖ (g a eₘ) eβ

and its domain eᵢ. Each new application in them costs less than 2i. Copying a preserves every labelled subtree it contains, without increasing any count of distinct nodes. At S A c v f g a d with d:eᵢ and any further list, replace every occurrence of that entire prefix through d. This loses a node of value at least 2i even if the prefix through a remains in another operand. The same strict decrease applies. The new lower nodes may be numerous but do not affect that comparison. This excludes all cases of S, without imposing any condition on the argument it duplicates.

## Fourth test. Which ordinary lambda can remain?

The minimum must therefore be

    T a l₁ … lₙ       T = L C V b       n ≥ 0
    F = Πy:C.V y eⱼ   T : F             b : ⟦C⟧ₘ(V y eⱼ) .

The domain and return sorts q,r and rule (q,r,s) are old. The expressions themselves need not use just the old sorts. All proper subtrees handle their assignments. In particular T does. The last operand and its operator must both expose lambdas by the [noncrossing argument](2026-12-16-reusing-a-reduct-of-a-recorded-assignment.md#first-test-what-a-cofinal-reply-buys). When n = 0 this requires a itself to expose a lambda.

**There must be a bare occurrence of the identical labelled T inside a or the list.** Bare means it is not the immediate operator of an application. To prove this, develop every T u in the whole tree, replacing it by b u′ eₘ where u′ has undergone the same operation recursively. This is a finite reduction, using the actual prefix equations. T has no proper occurrence of itself. Equal nodes are processed alike, also when calls are nested in their operands. Unless T occurs bare, its node of value at least 2m+1 disappears. All contributions from the calls that replace it have values at most 2m. An ancestor rebuilt as an identical copy of T would already have to pay for that copy from its own former value. There is no increase at any higher value. Thus the new tree would be smaller, contradicting invariance of H. This proof is about an argument occurrence in a changed representation. It does not require the original missed sorting to contain T, or any particular product shape.

### Open the bare occurrences

In the same transformation put a fresh z in place of each bare T, with the same z throughout. Let M(z) denote the result. Thus M(T) is the development used above. Test ordinary legality of the labelled tree M(z) in Γ,z:F. This context is ordinarily valid even if the exact F is not R-sorted.

If that test succeeds, **every request below M(T) with no possible R reply at the required class must contract a copy of T against an outside operand**. This holds for each reduction path to that request. In particular z must be able to occur in immediate operator position in a reduct of M(z), even though it starts in argument positions.

To see this first note H(F,s). Repair C at q, extend by a fresh y with that declaration and use H(V y eⱼ,r) at any requested reduct. The latter follows by the same count used for the partial L test, losing the charge through b. Form the product. Now for every R-sorted U below F use Γ,z:U. The comparison of charges for M(z) still works. Ordinary context conversion gives the same open legality. For each mapped ancestor, any of the three comparisons contributing to its new value would persist on putting T for z, by ordinary substitution and conversion. At that specialization the class is the old one, by the labelled tree property. A variable-headed old spine stays variable-headed. Hence no mapped node costs more. The bare occurrences are now free and the new internal applications still cost at most 2m. Minimality gives H on the open tree at its ordinary assignment.

On a path without a crossing, enclose each inserted T in a box. Outside moves project to moves on M(z). Join all residual contents after the finite path, using T itself if there are no boxes left. By H(T,F) obtain an R reply at this request, say T′:W with F ↠ W. By H(F,s) find an R-sorted U below W. Now use the preceding open reply in Γ,z:U and substitute T′ at exactly U. The resulting subject is reachable below the request, including when some boxes have been discarded or copied. The assignment is convertible to the target by specialization, so a join and assignment reduction suffice. At a first crossing the same projection before it exhibits z in operator position.

Accordingly either the ordinary application comparisons already need the actual T, or the use of an unapplied copy must lead to a real beta interaction in an unanswerable request. The ordinary test can fail when a later dependent argument works only at the actual value. No claim that z can always be introduced is used.

## Fifth test. Break both simplifications in positive examples

Use the old one-sort table ★:★. In the following displays the subscript of I or K is its output index. P and L use indices inferred from their actual parameters. Take

    R₀ = K₁ ★ ★ ★
    C  = P ★ R₀                          C₀ = Πy:★.★
    a₀ = L ★ R₀ (I₂ ★)
    V  = K₁ C ★ C
    b  = Iᵢ C                            i > 2
    T  = L C V b                         D₀ = Πx:C₀.C₀ .

These trees reduce respectively to the indicated constants or identities. In particular C ↠ C₀, a₀ ↠ λy:★.y, T ↠ t₀ = λx:C₀.x. Ordinary compatibility suffices for their labelled typings.

### One comparison really can require T

Use the normal R-valid context

    J : D₀ → ★,   r : J t₀,   z : Πw:D₀.J w → ★ .

Put a = L ★ R₀ (K₂ ★ ★ (z T r)). Then a:C by conversion and T a reduces to λy:★.z t₀ r, which has the exact R type C₀ in the stated context. Thus H holds, by confluence. Both operator and operand expose lambdas. The bare T under z in a cannot be opened as in the fourth test. In the open tree, z w requires J w at the next input, whereas r has class J t₀. These normal forms are different. The occurrence of T under that neutral z cannot itself contract against another operand. This control uses an actual dependent comparison and the occurrence under z survives in the normal form.

### A bare copy really can be called

Use α = β = 1, 1 < j < k < l < m < i. Write U for the third domain projection of K₁ at parameter sorts ★,★. It reduces on inputs X,Y to λd:e₁.Y. Write U₂ᶜ for its second codomain projection and K₁,₃ᶜ for the third codomain projection of that same K₁. Set

    M = U₂ᶜ ★ ★ e₁                      M ↠ e₁ → ★
    B = K₁,₃ᶜ C ★ C e₁                  B ↠ Πy:C.e₁ → ★
    c = Kⱼ C M (U ★ C)
    v = Kₖ C B V
    f = Kₗ C (P C V) T
    g = Iₘ C
    G = S C c v f g
    a = (L C V G) a₀ .

Here Kⱼ and Kₖ use a second sort at level 1, an instance of the unrestricted second parameter. At G the input and output families Cₓ and Dₓ(y) of S are both convertible to C. The rule is the old (★,★,★). We have G:⟦C⟧ᵢC up to conversion, and G ≡ b. The tree a has type C and exposes the same lambda as a₀. In particular

    T a ↠ b a eᵢ ↠ a ↠ G a₀ eᵢ ↠ f a₀ eₗ (g a₀ eₘ) ↠ T a₀ ↠ a₀ .

The T inside f is initially bare. The indicated path calls it. Replacing this bare T by a variable of type D₀ preserves ordinary legality. The application to a₀ will actually demand the variable as an operator. Nevertheless H holds, since the eventual normal identity has type C₀ by R. This example shows the interaction itself, without purporting to exhibit an unanswerable request.

### Why changing just the weights can fail

Consider the two isolated head replacements on the **same** a, with these exact labelled trees.

    T a       ↠ b a eᵢ
    G a eᵢ    ↠ f a eₗ (g a eₘ) .

Suppose every distinct application node receives a nonnegative integer weight depending only on the conversion classes of its operator and operand. The argument also works if variable-headed nodes are exempt. Sum these weights and break ties by nonsort nonvariable leaf count. For nonincrease of the sums, let R be the weight of T a and E the sum of the two outer node weights in b a eᵢ. In the first replacement the whole prefix T remains in a, so R ≥ E. In the second, G remains in a. The removed pair has weight E since G ≡ b. The new final application has weight R because f a eₗ ≡ T and g a eₘ ≡ a. Both inner pairs are new and distinct. Thus

    E ≥ R + weight of the four inner nodes .

The new nodes cannot already occur inside a because each contains a properly. The pairs are distinct by their different heads. Consequently the sums tie, and the second replacement **increases** the leaf count. Indeed a already contains G, and the right side uses a twice in addition to f and g. Both controls are H-positive. This disproves uniform descent on the raw head replacements for this class of weight assignments. It does not rule out using the particular requested reduct, or a different treatment of real applications.

### Raw check

Python 3.12.4 with j,k,l,m,i = 2,3,4,5,6. In order for the two sources and their replacements this prints the pairs (1,70), (2,62), (2,107), (5,143). The first component counts distinct application nodes outside the shared operand. The second counts labelled nonsort leaves with multiplicity. This only checks the syntactic counts, independently of any assigned weights. The displayed typings and conversions were checked by hand.

```python
def app(*xs):
    t, *args = xs
    for z in args:
        t = (t, z)
    return t

def nodes(t):
    if isinstance(t, str):
        return set()
    return {t} | nodes(t[0]) | nodes(t[1])

def size(t):
    if isinstance(t, str):
        return int(t[0] not in '*e')
    return size(t[0]) + size(t[1])

V0 = app('K1','*','*','*')
C = app('P1','*',V0)
a0 = app('L12','*',V0,app('I2','*'))
V = app('K1',C,'*',C)
b = app('I6',C)
T = app('L16',C,V,b)
M = app('Uc','*','*','e1')
B = app('Kc',C,'*',C,'e1')
c = app('K2',C,M,app('U','*',C))
v = app('K3',C,B,V)
f = app('K4',C,app('P1',C,V),T)
g = app('I5',C)
G = app('S6',C,c,v,f,g)
a = app(app('L16',C,V,G),a0)
r1 = app(T,a)
s1 = app(b,a,'e6')
r2 = app(G,a,'e6')
s2 = app(app(f,a,'e4'),app(g,a,'e5'))
for t in (r1,s1,r2,s2):
    assert nodes(a) <= nodes(t)
    print(len(nodes(t) - nodes(a)),size(t))
assert size(s2) > size(r2)
assert T in nodes(a) and G in nodes(a)
```

## Outcome

Universal historical EP fails exactly if an indexed tree as in the fourth test fails H. The forward implication uses finite support, the whole-cone trap, reflection and compilation. The converse uses ordinary subject reduction. The argument permits nonfunctional tables, arbitrary further applications and unbounded local contexts. It makes no claim of a counterexample, a finite search bound or a normal form of the original missed judgment. The [printed rule](../research/claims/C001.md) has a separate negative answer.

The new exclusion removes all auxiliary heads, even when a duplicating one and its entire prefix survive inside the actual input. The remaining case needs a **real abstraction** with an old rule, and a bare copy of that very closure. Merely applying all copies which already have operands is insufficient. Independent checks of the compiler and count identified the K helper repair, the maximum rule for projection types and the paired weight obstruction. A further review checked the opening argument including its ordinary legality hypothesis.

The problem remains **open**. The next question is how to use the specific request that lost all R replies. A shared closure can survive while the call is expanded, but that does not force another demand for its return. Can one charge reuse only when the old open return actually needs a new reduction?
