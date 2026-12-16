# Audit of the closed counterexample to expansion postponement

16 December 2026 · [Issue 140](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/140) · [Baseline ae84370e6325ee8a3839ac13d66cf969cb822cd1](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/ae84370e6325ee8a3839ac13d66cf969cb822cd1) · [Proof note](../notes/2026-12-16-independent-test-of-the-paired-return.md)

**Verdict. The negative answer holds for the traditional abstraction rule.** I found no material defect in the baseline proof or its replay. In the single-sort PTS with e:e and (e,e,e), let M be `Paired.counter`. The checked results give

    [] ⊢D M : e
    ∀ m T, M ↠ m → ¬ ([] ⊢R m : T).

Here ↠ includes zero steps. At m = M the second line already contradicts the first premise of any proposed final expansion, whatever its intermediate type. It also excludes direct R typing. The proof of the first line starts from a different term, `seedClosed`. Moving from that seed to M in **ordinary** typing is essential.

The decisive rule is [Has.abs](../formal/FrontierResearch/Rules.lean#L69-L85). To type λx:A.b with body assignment B, the very same judgment must sort Πx:A.B. Once weakening and final reductions are absorbed into the relaxed tree below, the product premise contains a smaller proof sorting B. The counterexample forces B to be a reduct of the next product, under the appropriate binders. The classification-based rule lacks that subproof.

Line numbers, hashes and the supplemental replay below refer to the [original checkout](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/ae84370e6325ee8a3839ac13d66cf969cb822cd1). For the revised generator, see the [certificate comparison](paired-return-simplification.md).

## Which question does this settle?

Fix the old assignment B and the requested type A. Keep the context and subject unchanged. The [approved question](../research/problem.md) and [Lean definitions](../formal/FrontierResearch/Rules.lean#L87-L108) distinguish these tests.

| Step from m : B to m : A | Required path | Extra typing |
| --- | --- | --- |
| Ordinary conversion in D | B ≡β A | D sorts A |
| Reduction in R | B ↠ A | None |
| Historical final expansion | A ↠ B | R sorts A |
| Adams's printed expansion | B ↠ A | R sorts B |

I read the original displays and compared the files to [the source digests](../sources/sha256.txt). All five matched (`proc.ps` after gzip decompression, `lego.pdf`, `poll.pdf`, `original.pdf`, `barthe.pdf`). I inspected the PostScript operands and glyphs in the 1992 proceedings and used Poppler on the PDFs, including rendered rule displays.

* **Pollack.** [Båstad 1992](https://www.lfcs.inf.ed.ac.uk/research/types-bra/proc/proc92.ps.gz), pp. 274–276 and 279–280, Tables 5–7. Take constants = sorts = {e}. The tables are decidable. The reduction glyph defined on p. 275 occurs in opposite operand orders for reduction and expansion in Table 6. Expansion sorts the new type. The er-exp line lacks the er subscripts used elsewhere. Table 7 and Conjecture 3.1 suffice independently of that typography. They require reduction-only typing of the same term at a reduct of the requested type. Both premises of r-lda carry r, including the product. In [The Theory of LEGO, pp. 87–91](https://era.ed.ac.uk/bitstream/handle/1842/504/Pollack_pdf?isAllowed=y&sequence=2#page=98), TEXP confirms the order. Uppercase RED drops the target sort check on reduction. Lowercase red retains it. After Definition 4.11 Pollack derives weak subject reduction from EP. Lemma 4.12 gives the converse for red and RED. Lemma 4.13 also requires predicate reduction and type correctness conditions beyond functionality.
* **Poll.** [Definitions 1 and 3, Theorem 2 and Problems 5–6](https://kar.kent.ac.uk/21695/1/expansion_postponement_for_normalising_poll.pdf#page=3) give the split system, its restriction obtained by removing expansion, ordinary subject reduction and the reduct formulation. Problem 5 asks for A ↠ A′ with R typing at A′. [Corollary 13](https://kar.kent.ac.uk/21695/1/expansion_postponement_for_normalising_poll.pdf#page=7) prints the reverse direction and concerns systems with normalising types. The audit uses Problem 5. No normalisation premise enters the replay.
* **Adams.** The [TLCA 23 sheet](https://tlca.di.unito.it/opltlca/problem23.pdf) prints two forward reductions and checks the old type in the second rule. `Rules.printed_iff` absorbs it into reduction. With ordinary inputs, M also defeats this printed target. With inputs already derived using only the printed replacement, relabelling gives a trivial positive statement. The latter reading changes the input. [C001](../research/claims/C001.md) illustrates the difference between the targets even with ordinary inputs. Its variable can receive the requested redex type by a genuine last expansion.

### Two presentations that need separate treatment

Pollack retracts a functional-system argument on p. 271. There is also a separate suggestion of semi-full EP on pp. 274 and 280. The singleton table is full and has decidable typed sorts, so this deserves attention. Tables 10–11 and Lemmas 4.3–4.4, pp. 284–286, replace the product check at abstraction by a domain check and side conditions. They compare ordinary systems and give a syntax-directed result up to conversion. Neither supplies the Table 7 product proof in R. Reading the suggestion as Conjecture 3.1 for all semi-full systems conflicts with this witness.

[Barthe, Definition 2, Figure 1 and §3.2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7F96FF1C8E04E3C4932AA574FFBD219A/S0956796899003573a.pdf/div-class-title-type-checking-injective-pure-type-systems-div.pdf#page=3) also matters because this table is injective. In Definition 15, lowercase r is the unchecked reduction variant and uppercase R is checked. Adding a sort check can only restrict possible derivations. [Figure 3 and §5.2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7F96FF1C8E04E3C4932AA574FFBD219A/S0956796899003573a.pdf/div-class-title-type-checking-injective-pure-type-systems-div.pdf#page=12) use a defined classification of the lambda (`elmt`), with no product derivation at abstraction. Product formation also uses classification of its domain. Proposition 18 compares full judgments with conversion. Definition 22 removes conversion from **Figure 3** and Proposition 24 concludes in that relation. Applying those propositions would give the classification-based assignment at e itself since e is irreducible. Transferring it back after removing conversion would require at least the missing R product proof at abstraction. The short attribution on the TLCA sheet cannot resolve this distinction.

## Checking the translation

[Rules.lean](../formal/FrontierResearch/Rules.lean#L6-L85) uses an arbitrary pair of relations on sorts, five term constructors and newest-first de Bruijn contexts. [Delay.P](../formal/FrontierResearch/Delay.lean#L22-L23) instantiates both relations by True on Unit. This gives exactly one axiom and one product triple. The object sort e is syntax (`Tm.sort ()`). Its self-typing adds no axiom to Lean.

* A fresh declaration becomes index 0 with its type shifted once. Weakening shifts both subject and assignment. [Lookup](../formal/FrontierResearch/Regular.lean#L27-L45) shifts once more for each later declaration. Under λ and Π, renaming and substitution leave the domain at the old depth, preserve the new index and shift older images in the body. `single` substitutes the operand for 0 and decrements higher indices. Thus application uses the literal operand in the codomain. Bound names disappear.
* `Red` is finite compatible β reduction. Congruence includes both fields of every binary constructor, including annotations. It permits an arbitrary path in either field by reflexivity and can be sequentialised by changing one field at a time. `Conv` adds symmetry and transitivity. Even if a raw zigzag used out-of-scope intermediate terms, [Conv.join](../formal/FrontierResearch/Beta.lean#L158-L243) gives forward paths from the two scoped endpoints. Such paths preserve scope. There is no η, cumulativity, or rule to replace a subject by a convertible one.
* `Has` fixes the mode through **all** premises. `conv` checks the new type and requires ordinary mode. `reduce` requires mode `.only` and leaves the subject unchanged. For Poll's full split system translate a D conversion by first reducing the old type to a common reduct, then expanding to the new one using the translated sorting premise. Conversely, expansion gives conversion by symmetry. For reduction, ordinary [regularity](../formal/FrontierResearch/Regular.lean#L141-L156) gives a bare sort, which stays fixed, or a sorting derivation for the old type. Ordinary subject reduction then sorts the new type for conversion.
* Pollack and Barthe restrict weakening to atomic subjects. Every such R proof is a Lean R proof, so the exclusion transfers directly. The positive direction also works. Transport a typing into an atomic-weakening context along a renaming preserving lookups. Require the target context to type the sort axiom and each variable at lookup. These conditions hold in the empty context and extend by start and **atomic** weakening. A source weakening simply drops one image. Under a product, transport the domain before extending. Under a lambda, transport its product proof first and invert it for the domain, stripping final type changes. Atomic weakening cannot conclude on a product. Application commutes with renaming, and the type-change paths rename too. Use the identity on the empty context.
* The reduct formulation is [Repair.Infer](../formal/FrontierResearch/Repair.lean#L8-L35). `drop` forgets the final sorting proof. Conversely `finish` uses **uniform** inference also on the ordinary typing of the requested type when available. A sort has only itself as reduct. This gives the required R sorting, or the direct ending for a bare sort. For this witness even one instance of `Infer` at M and e fails, independently of the uniform converse.

## The positive judgment and the six contractions

Use [the syntax generator](../experiments/paired-return-independent/syntax.py) and [the positive generator](../experiments/paired-return-independent/positive.py). The relevant names below are those in the generated input at this revision. C and H denote `progC` and `progH`, while Cᵀ and Hᵀ denote `declC` and `declH`. Each program abstracts over the six domains of the corresponding declaration. Its inferred product type **ends in e**. The variable declarations instead end in the respective program bodies `codC` and `codH`. Confusing these types would invalidate the construction.

In [Hᵀ,Cᵀ], l is `#0` and d is `#1`. Write S for `bump`, + for `plus`, Δ and Δ₁ for `bigD` and `bigD1`. The two products differ only in their innermost body. Here `leftRow` and `rightRow` both form Πk:((e → T) → e). k (λt:e.b), using distinct six-argument calls to supply T and b. The call supplying b forces the next bound.

    seedClosed = Πd:Cᵀ. Πl:Hᵀ. C Δ Δ₁ H l (S C) (S d)
    counter    = Πd:Cᵀ. Πl:Hᵀ. leftRow H l (S C) (S d)

The syntax generator shares raw terms **after** resolving local names. The two generators emit ordinary definitions and proofs. `Walk` proves substitution under a specified number of lifts. `Safe` proves invariance for every substitution there. `View` proves lookup for every older suffix, and `Good Γ m T` requires R typing for every such suffix making the combined context valid. `more` reassociates lists. It cannot remove a needed dependency. `lamGood` uses the actual body's assignment and a separate sorting proof for that assignment to build the product. `appGood` reduces the function's product domain and the argument assignment to a common term. It then uses exact application and a proved instantiation equality. No converse reduction is available.

| Generated proof | Check at the point of use |
| --- | --- |
| `p8267`, `p15434` | Sort Cᵀ and Hᵀ in the empty context. |
| `p15452`, `p15581` | Assign C and H the six-domain types `t4451` and `t4478`. |
| `p21125`, `p21126`, `p21127` | Join at `t5780` for the last argument. Type `pairedNode310` (seedT) at e in `c17435` = [Hᵀ,Cᵀ]. |
| `p21129`, `p21130`, `SeedProof.checked` | Close the inner and outer products. `done` instantiates the empty suffix and supplies actual empty-context validity by axiom and impossible lookup. |

This rules out vacuity of the conditional `Good`. [Subject.sound](../formal/FrontierResearch/Subject.lean#L127-L142) turns the resulting R proof into `typedSeed` in D. Its reduction case uses ordinary regularity and **D** subject reduction. The latter is proved first. [Subject.contract and parallel](../formal/FrontierResearch/Subject.lean#L48-L128) use product inversion at a common reduct, conversion of the argument to the original domain, substitution, and conversion back at the sorted result type. Context change handles binder domains. [Red.preserve](../formal/FrontierResearch/Beta.lean#L247-L254) lifts the parallel proof to paths. There is no appeal to subject reduction for R.

[compute6](../experiments/paired-return-independent/negative.md#two-shifts-on-six-arguments) (lines 289–299) performs six β steps, each under the remaining applications. [first](../experiments/paired-return-independent/negative.md#instantiation-on-the-candidate) (lines 411–421) identifies the literal seed and uses the six actual left domains. [reaches](../experiments/paired-return-independent/negative.md#exclusion-of-both-endings) (lines 457–483) lifts the contraction under both closing products. Ordinary subject reduction keeps type e. In fact the same two endpoints refute even weak subject reduction for this R, since `SeedProof.checked` holds and `negative` applies at reflexivity.

## Why every attempted R proof fails

### Every reduct and every assignment

[Track, Tree and assignment](../experiments/paired-return-independent/negative.md#a-bound-stable-under-reducing-the-subject) (lines 29–167) separate a syntactic calculation from an arbitrary actual derivation.

1. `Track i X b T` follows operators and lambda bodies to variable i. Start returns X. Abstraction shifts i and X in the premise and builds a product. Application requires a literal product bound and plugs in the written operand. `Sup Γ i X` means **X ↠ V** for the actual lookup V. Both relations are independent of the typability of later rows.
2. `Track.map` only requires the distinguished variable to map to a variable. In the β case of `Track.step`, substituting w sends i+1 to i and cancels the shift of X. The output bound is unchanged. For application congruence, invert the reduced product, substitute the original operand along the codomain reduction and then propagate the operand reduction through all copies by [Root.arg](../formal/FrontierResearch/Root.lean#L19-L21). Lambda congruence also reduces the annotation. Reflexivity and transitivity retain arbitrary interleavings. A product cannot be a tracked subject. This covers reductions before a wrapper is fully applied or contracted.
3. `relax` takes **every** R derivation to some finite `Tree`. Sorts and products can have arbitrary assignments there. Product formation drops the domain proof but keeps the codomain sorting. Abstraction keeps both the body typing and the product sorting. Application keeps both premises. `Tree.move` handles weakening, including the extra shift below a binder, and `Tree.down` absorbs any final reductions. Ordinary conversion would require an impossible mode equality.
4. For the **same** tracked subject, `Track.out` composes the bound with unique lookup and its reductions, rebuilds a product in the lambda case, and projects the reduced operator codomain at application. It then instantiates that codomain at the same operand and composes with any remaining assignment reduction. Together with `Track.step`, `assignment` gives T ↠ W for **any** tree assignment W to **any** reduct of b. Mere convertibility here would leave a gap.

### Why the next bound always exists

[Reads and Six](../experiments/paired-return-independent/negative.md#two-shifts-on-six-arguments) (lines 234–299) handle arbitrary raw arguments. `Reads K g` says K after any simultaneous substitution is g on images 3,2,1,0 in that order. The first two of six arguments can affect domains. They disappear only from the terminal body. `fill` uses five lifts down to zero, and `Reads.fillEq` cancels the residual shifts. `Six` tracks a chain of six products with this terminal K. `Six.wrap` moves under two lambdas, consumes two products, then adds two back. The two substitutions use five and four lifts at K, so each fixes the four indices. `Six.run` consumes all six without requiring argument typings.

The lemmas from [scope through rightRead](../experiments/paired-return-independent/negative.md#instantiation-on-the-candidate) (lines 307–409) check these claims on the generated terms. In particular, highX and highZ are under two binders, lowQ under one. In `wrap` the old operator shifts twice. In `result`, T shifts once in e → T, and in `tag` the payload shifts twice past k and t. The identities for `plus`, `bump` and `result` are substitution identities. `asLeft` and `asRight` tie those expressions to the literal codC and codH before `leftRead` and `rightRead` generalise them.

[State.valid](../experiments/paired-return-independent/negative.md#exclusion-of-both-endings) (lines 429–479) tracks positions two and four of either state against Hᵀ at 0 and Cᵀ at 1. `initialOK` starts with the two exact six-domain declarations and wraps `#1` once. `State.preserve` wraps the appropriate component on each transition. `State.gives` uses the H bound and rightRead on the left, then the C bound and leftRead on the right. Thus the **bounds**, without assuming steps between the rows themselves, follow

    left(h,l,c,d)   ↦ right(h⁺,l⁺,c,d)
    right(y,r,c,d)  ↦ left(y,r,S c,S d).

Primitive recursion gives `stage` at each natural number. `stageOK` and `forever` supply the series for all indices. No infinite proof object or stabilisation assumption is needed.

### Where the descent is strict

In [loss](../experiments/paired-return-independent/negative.md#strict-descent) (lines 180–226), the row is Πk:A. k (λt:e.b), with shifts implicit. [Red.pi_inv](../formal/FrontierResearch/Beta.lean#L89-L98) exposes the reduced domain Y. [Root.fromApp](../formal/FrontierResearch/Root.lean#L23-L49) allows a root contraction even after reducing the operator. Here `rigid` forces that operator to remain `#0`, excluding the contraction. `Root.fromLam` preserves the lambda and yields its actual annotation L and a reduct of the twice-shifted payload.

Invert the purported tree through product, application, lambda, then the **product premise** of that lambda. Let f index the function proof, z the lambda body proof and k the extracted proof sorting the body assignment W. The outer index is

    n = (f + (z + (k + 1) + 1) + 1) + 1 = f + z + k + 4.

The recursive call uses k < n. `assignment` gives sh²(F(j+1)) ↠ W. `Series.up` twice supplies precisely that shifted series in L :: Y :: Γ. The induction generalises the context, series, stage, subject and assignment. It never assumes a decrease in term size or a bound on reduction length.

Finally [negative](../experiments/paired-return-independent/negative.md#exclusion-of-both-endings) (lines 489–512) inverts the two closing products after *arbitrary* reductions Cᵀ ↠ X and Hᵀ ↠ Y. In `[Y,X]`, the lookups are sh Y at 0 and sh² X at 1. Renaming the two paths and erasing shifts only on the closed **sources** gives both Sup premises. Inverting the two product trees now exposes the required contradiction. `noEnding` discards everything but the R premise in either branch. [The driver](../experiments/paired-return-independent/replay.py#L79-L105) discharges `reduceTarget` with the checked seed, proves the explicit conjunction `closedWitness`, and specialises a proposed universal EP to Unit and P. `historical` quantifies over `S : Type`. One finite instance suffices for the unrestricted negative answer.

## What ran and what the checks establish

**PASS · Unchanged fresh replay.** HEAD, origin/main and GitHub main agreed at the pinned revision at the start. The local main ref was older. The worktree started clean with no local oleans. With the specified Elan installation first on PATH, I ran from the root

```sh
export LEAN_NUM_THREADS=1
/usr/bin/time -l nice -n 15 python3.12 -B experiments/paired-return-independent/replay.py
```

Python 3.12.4, Lean 4.33.1 release `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, arm64 Darwin. Exit 0, 51.53 seconds wall clock, 4,382,818,304 bytes maximum resident size. No cache flag or negative-only flag. [replay.py](../experiments/paired-return-independent/replay.py#L18-L69) built the following modules, in order, into a fresh temporary directory, set LEAN_PATH there and used `lean -j1 -DElab.async=false -DwarningAsError=true --stdin`.

    Rules Beta Regular Repair Application Subject Root Parallel Development Delay

| Input | SHA-256 |
| --- | --- |
| Concatenated ten Lean sources, no separators | `74f5f241bef4e33fee03d70d137c607ca7a3495c9f708b6f5d85ae2fbbdf1a7f` |
| Complete stdin, 1,576,524 bytes, 22,074 lines | `811a1d6c64ecb869efd9c0ee330604efa431b9d3cebac2a3d19c1c200de13fd0` |
| formal/lean-toolchain | `52e96a84e7ba88b3f9f74c1c621b8aa56a41de57c95c8e5a027d1366990dc5cb` |
| research/problem.md | `b4477a3da776c302a95c34b81086d809e2060118045609d6f211ac9e97adb5ea` |
| negative.md | `ba6fb751efe638b77ad79d0963148ee591f364689935ca606a7362ba17c35061` |
| syntax.py | `91042b22a79ac675b368125fdfdc28a8224c6f7fe8bba186f6577e9e457a283e` |
| positive.py | `31b910d1efa2e3c8f841bd0161a786305e1a7c1ef2dbb60c7dacc0dbf97e0629` |
| replay.py | `d42dc03f09cfecc9587e97cac56f2bcb145ba68b55e9fce6e2cdbaa6dceee11d` |

**PASS · Integrity and trust.** The driver prints hashes without enforcing the published values. Its axiom test checks for expected strings. I compared each of the ten files, the pin, problem, proof note and four replay inputs byte-for-byte against `git show <baseline>:<path>`. I also captured the generated bytes in a separate in-memory Python run by replacing only the call to `replay.kernel` with a byte collector. I recomputed both digests with SHA-256 and checked them against the note and the live output. The six Lean fences, inserted syntax, positive proofs and driver tail together have one import, eight checks and seven axiom commands.

I read all eight reported types. The seven reports for `negative`, `reduceTarget`, `SeedProof.checked`, `typedSeed`, `closedWitness`, `refutes` and `historical` each gave exactly **propext, Quot.sound**. `noEnding` is type-checked by the driver and has a separate axiom check below. The ten imports form a linear chain. I checked them and the generated text for holes, added axioms, unsafe or opaque escape routes, custom elaboration, native decision or evaluation, foreign implementations and trust-setting overrides. I found none. The width tests use ordinary `decide` or definitional equality. The arithmetic proofs use `omega`. Python selects proof terms and could select an unintended statement, which is why the declarations and endpoints matter. Lean checks the emitted proofs. This relies on the installed toolchain and its core, with no second kernel implementation tested.

**PASS · Independent finite controls.** Separate read-only Python stdin checks parsed the generated constructor graph. Free indices were ∅ for C, H, both declarations and both closed terms, {1} for highX, {0,1} for highZ, seedT and the first row, {0} for lowQ, and {0,1,2,3} for both terminal bodies. Both six-domain lists matched. Capture-avoiding head substitution, lifting the operand at binder depth and decrementing larger indices, yielded the stated first row exactly. Counting each raw constructor once per occurrence in the closed terms gave

    2640703 → 2952605 → 3443049 → 5501203 → 4267433 → 4777599 → 4382253.

An independent check used the statements of numbered `Red` and `Good` declarations in order, ignoring the generated proof bodies. It checked 896 reduction claims by β, compatibility, identity and composition, and reconstructed 1,523 typings (344 variables, 247 products, 153 lambdas, 779 applications). It used earlier prefix judgments, lookup shifted by index + 1, product checks at abstraction and directed joins at application. Mutating lookup to shift by the index alone changed 238 cases, all rejected. These local checks corroborate the finite seed. Universal exclusion rests on the proof above.

**PASS · Additional Lean check.** To test the weakening issue I copied `Has` in memory as J with an extra restriction on `wk`, leaving the baseline untouched. The probe checks the two width-zero claims and the two open widths, rejects `Infer` and `Printed` on every reduct, and proves

    R P [] seedClosed e →
      J P .ordinary [] counter e ∧ ∀ m T, Red counter m → ¬ J P .only [] m T.

The premise is exactly `SeedProof.checked` from the full replay. The probe uses the negative blocks alone and keeps this premise explicit. The first probe hit a recursion limit on widths and inherited section variables in J. Reopening the namespace and locally raising elaboration recursion depth for the width checks fixed those probe errors. With fresh imports the corrected input was 38,862 bytes, SHA-256 `afec49a913d692ee850c1273cfe0762402323de72cd3e7b9164ee51538bde4d9`. All six extra axiom reports gave only `propext` and `Quot.sound`.

**Repository checks.** I ran the read-only checks from `scripts/check.py` via Python stdin. Registry, experiment manifest, links and freeze checks passed. The orphan, integrity, hygiene, state and typesetting scans reported no warnings. The Lean reference scan reported 16 pre-existing line-link warnings in older documents. I separately checked the local links, line ranges and section anchors in this review. I skipped the general test harness and clone-based reproduction because they create temporary Lean sources or other checkouts. The dedicated baseline replay above ran in the assigned worktree.

**Limits.** This review covers the [#139 baseline](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/139#issuecomment-7757924371). I compared the classification and normalisation hypotheses. The proofs of those results, downstream consequences in the note and shorter replacements are outside this audit. I did not run the full library build or the separate cached consequences block. The remaining interpretation risk is which presentation a reader means by EP. In particular the printed arrow and the abbreviated injective-system attribution cannot be used interchangeably with Poll's Problem 5. The original intent behind the discrepant displays remains a matter of interpretation. No priority assessment is made.

<details>
<summary>Repeat the supplemental atomic weakening and closure check from the root</summary>

Use the same environment as for the full replay. This constructs the additional input in memory. After compiling the unchanged imports, the script sends the new checks through stdin.

```sh
nice -n 15 python3.12 -B - <<'PY'
import sys,os,subprocess,tempfile,pathlib,hashlib
sys.path.insert(0,"experiments/paired-return-independent")
import replay
rules=pathlib.Path('formal/FrontierResearch/Rules.lean').read_text()
j=rules[rules.index('inductive Has'):rules.index('abbrev D')].replace("Has","J").replace("wk {Γ m T A s} :","wk {Γ m T A s} : ((∃ i, m = var i) ∨ (∃ u, m = sort u)) →")
assert j.count("((∃ i, m = var i) ∨ (∃ u, m = sort u)) →") == 1
code=replay.negative()+r"""
set_option maxRecDepth 4096 in
example : width seedClosed = 0 := by rfl
set_option maxRecDepth 4096 in
example : width counter = 0 := by rfl
set_option maxRecDepth 4096 in
example : width seedT = 2 := by rfl
set_option maxRecDepth 4096 in
example : width (frames 0) = 2 := by rfl
example : ∀ m T, Red counter m → ¬ Repair.Infer P [] m T :=
  fun _ _ r ⟨_,_,d⟩ => negative r d
example : ∀ m T, Red counter m → ¬ Printed P [] m T :=
  fun _ _ r p => negative r (Rules.printed_iff.mp p)
#print axioms reaches
#print axioms noEnding
#print axioms loss
#print axioms Subject.sound
#print axioms Subject.reduction
end FrontierResearch.Paired
namespace FrontierResearch.Paired
open Delay (P)
namespace Audit
open Tm Regular
variable {S : Type}

"""+j+r"""
variable {G H : List Ty} {k : Mode} {a t A B : Ty}

theorem dom (h : J P k G (pi A B) t) : J P k G A e := by
  generalize z : pi A B = m at h
  induction h with
  | prod p _ => cases z; exact p
  | wk p => rcases p with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases z
  | conv _ _ _ _ i _ | reduce _ _ _ i => exact i z
  | _ => cases z

structure V (k : Mode) (G : List Ty) : Prop where
  star : J P k G e e
  get : ∀ {i T}, Lookup G i T → J P k G (var i) T

theorem grow (v : V k G) (p : J P k G A e) : V k (A :: G) where
  star := .wk (.inr ⟨(),rfl⟩) v.star p
  get h := by
    cases h with
    | zero => exact .start p
    | succ g => exact .wk (.inl ⟨_,rfl⟩) (v.get g) p

theorem transportJ (h : Has P k G a t) {ρ : Nat → Nat} (v : V k H) (r : Moves G H ρ) :
    J P k H (a.ren ρ) (t.ren ρ) := by
  induction h generalizing H ρ with
  | ax => exact v.star
  | start => exact v.get (r .zero)
  | wk _ _ i _ =>
    rw [ren_ren, ren_ren]
    exact i v (fun x => by rw [← ren_ren]; exact r (.succ x))
  | prod _ _ _ i j => exact .prod (i v r) (j (grow v (i v r)) (r.ext _)) trivial
  | abs _ _ i j => exact .abs (i (grow v (dom (j v r))) (r.ext _)) (j v r)
  | app _ _ i j => rw [ren_inst]; exact .app (i v r) (j v r)
  | conv hk _ _ c i j =>
    obtain ⟨_,p,q⟩ := c.join
    exact .conv hk (i v r) (j v r) (.trans (.red (p.ren _)) (.symm (.red (q.ren _))))
  | reduce hk _ d i => exact .reduce hk (i v r) (d.ren _)

theorem closed (h : Has P k [] a t) : J P k [] a t := by
  have v : V k [] := ⟨.ax trivial,fun l => by cases l⟩
  have w := transportJ h (ρ := id) v (fun l => by cases l)
  rw [ren_as_sub, ren_as_sub] at w
  change J P k [] (a.sub var) (t.sub var) at w
  rwa [sub_id, sub_id] at w

theorem forget (h : J P k G a t) : Has P k G a t := by
  induction h with
  | ax => exact .ax trivial
  | start _ i => exact .start i
  | wk _ _ _ i j => exact .wk i j
  | prod _ _ _ i j => exact .prod i j trivial
  | abs _ _ i j => exact .abs i j
  | app _ _ i j => exact .app i j
  | conv hk _ _ c i j => exact .conv hk i j c
  | reduce hk _ r i => exact .reduce hk i r

theorem bridge (d : R P [] seedClosed e) :
    J P .ordinary [] counter e ∧ ∀ m T, Red counter m → ¬ J P .only [] m T :=
  ⟨closed (Subject.reduction (Subject.sound d) reaches), fun _ _ r h => negative r (forget h)⟩
#print axioms bridge
end Audit
end FrontierResearch.Paired
"""
digest = hashlib.sha256(code.encode()).hexdigest()
print(len(code.encode()), digest, flush=True)
assert digest == "afec49a913d692ee850c1273cfe0762402323de72cd3e7b9164ee51538bde4d9"
with tempfile.TemporaryDirectory() as tmp:
 env=dict(os.environ,LEAN_PATH=tmp)
 replay.rebuild(pathlib.Path(tmp),env)
 sys.exit(subprocess.run(["lean","-j1","-DElab.async=false","-DwarningAsError=true","--stdin"],input=code.encode(),cwd=replay.FORMAL,env=env).returncode)
PY
```

</details>
