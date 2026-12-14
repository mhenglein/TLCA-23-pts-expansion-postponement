# Review of the penultimate crossing

14 December 2026 · [A141](../research/approaches/A141.md) · [C115](../research/claims/C115.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Readback

1. Adding the oldest parameter leaves each previous lookup valid. For the closed block the old assignment can be kept because its declaration depends only on earlier entries. The new lookup uses closedness and the exact R typing of the abstracted seven-node term. For the locals, lifting preserves the entries in range and fixes the new closed argument. The source spine is neutral with the normal assignment given by the product over the original source.
2. Both presentations first receive ordinary R typings by applying a closed abstraction to compatible actuals. In the right presentation weak head reduction reaches a normal product. Its factorization through any product reduct makes that reduct identical. The constant codomain returns a weakening of seven. Normality and principal inversion exclude all alternatives. Strengthening an R typing of this return would contradict the original seed. This does not imply normalization of declarations in Γ.
3. The new x and y have the given R-sorted declarations. The specialized redex can be typed at the unreduced annotation and body by joining the two assignments at the unsorted product. Application needs no sorting of that common reduct. Open-body absence is a contrapositive of exact substitution. If an assignment has no R sort, an assertion under its extended context may be vacuous. The original assignment W supplies a valid extension as well.
4. The earlier stage is retained in the C096 route by contracting the older variable inputs. The very next stage cannot recover a sort. C097's last-slot lemma would otherwise restore the seven-node typing. There remains exactly one Cut from that stage to the normal arrow. Reopening the wrapper under the two declarations gives the C096 crossing including its lost product and call. The fixed C114 slot follows directly by instantiating the split with one younger argument.
5. Each use of raise adds a closed parameter and two new locals, with the original target-length lower bound preserved. The shortened Return test carries the exact uniqueness and loss conditions. Its reverse implication uses ordinary sorting of the original seven-node term. No existence of the initial seed is asserted.

## Independent review

Separate read-only review found no gap in the placement of the enlarged crossing, use of unchanged actuals, uniqueness of the normal return or the quantifier over open-body assignments. It confirmed that the two presentations weakly normalize even though no such conclusion follows for the entire context. It suggested testing a closed lambda in place of the sort argument.

## Verification

Proof commit `c6056117d3ea63cf24c004f7aa2e9433e327e0de`, formal tree `54dc627b0a7fe5034cdded17e1d380699a936b8c`. The single-worker umbrella build passed. Of the 58 new theorem audits, 10 use no axioms, 37 use propext and Quot.sound and 11 additionally use Classical.choice.

Single-worker Lean 4.33.1 via `python3.12 scripts/check_formal.py` passed with 5,069 audited declarations and fresh kernel replay of 847 local modules. Registry build and check passed and Python 3.12.4 passed all 38 infrastructure tests. The committed revision's reproduction is recorded on issue 122.
