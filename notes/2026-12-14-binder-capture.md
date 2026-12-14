# A loop that depends on the predicate input

14 December 2026 · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/e7c19bed4fcddc9709e474cc583ca16aec9018b9) · [Review and checks](../reviews/binder-capture.md)

A closed type can have a reduction-only sort even if none of its reducts can be built by application and substitution from normal templates. We give two examples. In the first, one can keep the whole loop as a variable until a calculation has exposed the result. In the second, the loop depends on a variable bound inside the calculation. Even an untyped version of that method cannot represent the call.

**The [C107 comparison](../research/claims/C107.md) on the second kind of input is equivalent to historical expansion postponement (EP).** If EP fails, some such input must fail. We also give an explicit successful input under all the same syntactic restrictions. This separates classes of inputs. It leaves open both EP and its relation to [Six](../research/claims/C103.md) beyond the implications proved here.

## Precise results

Use [ordinary typing D and reduction-only typing R](../research/problem.md). A term succeeds if some reduct, including the term itself, has some R sort in the given context. Use ↠ for compatible β reduction and ⇝ for weak-head reduction. Normality includes annotations. Take e:e and product rules (s,e,e) and (e,s,e) for every s. Use

    B  = ΠX:e.(X → e) → X → e
    r′ = λX:e.λF:X→e.λy:X.F ((λv:X.v) y)
    r  = λX:e.λF:X→e.λy:X.F y .

As in C107, start with a closed R typing p:B→e, a path p r′ ↠ e→I with an R sort for I and a path p r ⇝ e→L. The comparison asks whether L succeeds. The second path stops at its first product. The sorts of the answers need not match.

The [new tests](../supplements/binder-capture/CaptureFinal.lean) use the following definitions.

* **Made** is the least class containing variables, closed under application and containing tσ whenever t is normal and all σ images are Made. There is no typing condition. Write **Outside** for a term with no Made reduct.
* **RawCall** holds of m if m = vσ for an arbitrary raw substitution, v ⇝ Πx:A.B for some A,B, and v has a Made reduct. The two paths from v need not coincide. The values of σ have no restriction.
* **OpenCall** holds of p if p r = vσ in the empty context. Require a [covered context](2026-12-14-neutral-reflection.md) Γ, an exact R substitution from Γ to the empty context, Γ ⊢D v:e, a path v ⇝ e→N and a reduct of v in [Closure](2026-12-14-head-delivery.md) at e in Γ. The final substitution may use values with no normal form. Exact means that each image has the actual substituted declaration as its R assignment. A convertible assignment alone does not suffice.

For every lower bound on local length, the comparison restricted to **OpenCall** is equivalent to Six. In Ω⁺ let G mean EP for every pure type system at the specified universe. Separately, in ★ let G mean EP for ★. The Lean theorems `universal` and `single` show that **each** of these restricted comparisons is equivalent to G.

1. Require that OpenCall fails for p.
2. Require that RawCall fails for p r.
3. In addition to 2, require that p, p r, I and L are all Outside.

The third restriction is called Hard. Its name makes no assertion about a particular answer. In particular we do not require that p r′ is Outside. There is a checked example with Hard and ⊢R L:e in every system with the stated mixed rules.

## A final exact substitution

The earlier Call test requires a Closure reduct of p r at e. [It implies OpenCall](../supplements/binder-capture/CaptureOpen.lean) on the stated inputs, by taking Γ empty and the identity substitution. Thus a successful comparison on OpenCall implies Six by the earlier theorem. Conversely assume Six. The earlier proof in Γ uses v's Closure reduct and its first product to give an R-sorted reduct of N. Exact R substitution gives an R-sorted reduct of Nσ. The path to e→N specializes to a path from p r to e→Nσ. By factorization this product reduces from the first product e→L. Hence L ↠ Nσ, as needed. No arbitrary preservation of R typings under β reduction is assumed.

### Why the class is strictly larger

In ★ start with the closed [inhabitant](../supplements/persistent-sorting/PersistentSorting.lean) of ΠY:★.Y. Under X:★, [transform its syntax](../supplements/binder-capture/CaptureSeed.lean). Transform domains and bodies recursively. Insert a second binder of type X→X after each original lambda or product binder. Supply λu:X.u after each application. Apply the transformed inhabitant to X and the identity on X. Call the resulting term b. The kernel checks X:★ ⊢R b:X by `Certify.sound` with fuel 70. This is a single typing certificate. The argument does not assume a general translation theorem.

There is [no normal inhabitant](../supplements/binder-capture/CaptureWitness.lean) of X in this context. A normal non-lambda has type convertible to ★ by generation. An application would require its normal non-lambda operator to have a product type, impossible. A lambda has type convertible to a product. Neither ★ nor a product can be convertible to X. Ordinary subject reduction now rules out any normal form of b. Set

    D(X) = Πh:(X→★).h b
    W    = ΠX:★.D(X)
    p    = λz:B.z ★ (λx:★.★→x) W .

D(X) has no normal form since h stays a variable. W has R sort ★. At r′ keep the inserted identity on W. At r the answer is W. [OpenCall holds](../supplements/binder-capture/CaptureStrict.lean) by leaving W as a variable of type ★ until after the generic calculation. The earlier Call and Test fail. Indeed W, p r and p are all Outside.

## Why templates cannot give W

[Made](../supplements/binder-capture/CaptureRaw.lean) survives renaming, substitution of Made values and weak-head steps. In a Made product the body is a normal template with a lifted substitution. A value supplied from outside cannot contain the freshly bound variable. The same decomposition holds for lambdas. This gives preservation at a root contraction and at a product return instantiated with a Made argument. We do not use preservation under arbitrary compatible reduction.

[Tag](../supplements/binder-capture/CaptureMark.lean) every lambda in D(X) by requiring its domain to be X or X→X, or its body to begin with a lambda of domain X→X. All of these tags persist under reduction. In the root case substitution fixes the marked variable up to index shift. A tagged subterm avoiding X contains no lambda and is therefore normal with a non-lambda root.

If a reduct of W were Made, its body would have the lifted template form. Each supplied image used there either avoids X or is a variable. In a tagged instance none can introduce a redex, even at the head of an application. The [general lemma](../supplements/binder-capture/CaptureOpaque.lean) below therefore forces a normal reduct of D(X), a contradiction. [Factorization](../supplements/binder-capture/CaptureCompare.lean) transfers the exclusion to p r. A Made reduct would itself expose a first product by confluence and standardization. Instantiating at ★ would give a Made reduct of W. A Made reduct of p would give one of p r since r is normal.

Every [Closure, program or application tree](../supplements/binder-capture/CaptureLimit.lean) gives Made. For programs, supply two variables as question and continuation, then use weak-head preservation and read off the exact argument. For finite telescopes use scope to fill unused positions with variables. Generated gives a Made reduct by following the fresh head through its normal arguments. Thus Outside excludes all of these presentations throughout reduction. This proof needs no Six assumption.

## Making the input essential

Map the one-sort construction to e. Typing transfers by the mixed rules. A normal form of the translated core would map back to a normal form in ★. In the context z:B define

    W(z) = ΠF:(B→e). D(F z) .

Here D(F z) substitutes F z for the marked variable, with capture avoided. [W(z) has R sort e](../supplements/binder-capture/CaptureBarrier.lean). The following two properties use different variables.

* For normal z, F z is normal with a non-lambda root. Reductions of the body therefore pull back to reductions of D(X). In the template argument above, if a substituted subterm avoids F, its original avoids X. Induction on the normal template gives normality of the **original** reduct of D(X). This proves Outside for W(r).
* Before z is supplied, every nonnormal subterm of W(z) mentions z. In particular if a part avoids z, the corresponding original part avoids X, hence is normal and stays normal on replacing X by F z. The outer product itself mentions z. This gives the exact invariance lemma `fixedArg` for the trimming operation below.

Take any direct input ⊢R A:e, x:A ⊢R C:t and ⊢R a:Y with Y ≡ A. Use

    p = λz:B.z A (λx:A.e→W(z)→C) a .

[The two paths](../supplements/binder-capture/CapturePair.lean) give

    I = W(r) → C[((λv:A.v) a)/x]
    L = W(r) → C[a/x] .

On the before side contract the copy of r′ inside W and keep the identity on a. Its exact R assignment is A, so I has an R sort. On the after side the product appears by weak-head steps. Both I and L are Outside by their fixed domain.

### Why an arbitrary last substitution cannot help

Suppose p r = vσ witnesses RawCall. Because v can reach a product by weak-head steps, neither v nor its operator can be a variable. The displayed shape forces v itself to be an application with a lambda operator. [Replace every nonnormal image](../supplements/binder-capture/CaptureTrim.lean) of σ by a variable to obtain τ. The operand still specializes to r, since a normal instance uses only normal images. A Made reduct of v gives a Made reduct of vτ.

Under the lambda for z the replacement can affect only nonnormal pieces avoiding z. [Trace the syntax](../supplements/binder-capture/CaptureShell.lean) to the head z and to W(z). None of their ancestors can be replaced wholesale. The head and W(z) stay fixed. Even if every other annotation, argument and remaining body changes, vτ still exposes Πd:E.Πw:W(r).T for some E,T by weak-head steps. A Made reduct would expose a product whose return at e is Made and contains a reduct of W(r) as domain. This contradicts Outside. This argument is untyped, including the instantiation at e. It proves the failure of RawCall and also excludes OpenCall. The same factorization excludes Made reducts of p r and p.

### Why the full question remains here

[L succeeds exactly when C[a/x] succeeds](../supplements/binder-capture/CaptureFrame.lean). For the reverse implication use the fixed domain with the recovered codomain and the mixed rule. For the forward implication invert a sorted product reduct. If W(r) has become U, apply the closed inhabitant of ΠY:e.Y to W(r) and reduce its assignment to U. Substitute that inhabitant in the codomain sorting. The unused binder disappears, leaving a sorted reduct of C[a/x].

A failure of G would supply the [C096 crossing](../research/claims/C096.md), of precisely this direct form, with no sorted reduct of C[a/x]. The preceding construction gives a failing Hard input. Conversely G implies the unrestricted comparison by C107. This proves all three equivalences, without assuming Six. For the positive control take A = a = e and C = x. Its answer is W(r)→e, already sorted. The extra domain can impose the exclusions while preserving either answer. A proof or counterexample must decide the remaining sorting obligation.
