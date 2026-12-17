# Global Attack Board — TLCA 23

> **Exploration mode.** Use Lean through stdin or temporary files outside the repository to test ideas. Keep publication frozen and add no `.lean` or `.tex` files here. See [AGENTS.md](AGENTS.md). Keep this file <= 120 lines.

## Negative answer · 16 December 2026

The [closed product](notes/2026-12-16-independent-test-of-the-paired-return.md) has ordinary type ★ in the one-sort system. No reduct has a reduction-only type. This excludes both historical endings with the traditional product premise for abstraction. The [independent replay](experiments/paired-return-independent/replay.py) passed with fresh imports on Lean 4.33.1. Read the [self-contained paper (PDF)](output/pdf/paired-return.pdf) ([LaTeX](paper/paired-return.tex)), [paper review](reviews/paired-return-paper.md), and [prior-work survey](notes/paired-return-prior-work.md). External review remains welcome. See [issue 139](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/139). Keep `.exploration-mode` in place (allowlisting `paper/paired-return.tex`).

The [17 December edition](reviews/paired-return-paper.md) includes Song’s criterion and the revised account of cut elimination. Both witness replays passed. See the [research guide](docs/research-guide.md) and [archived branch tips](docs/branch-audit.md).

## Exact target
- **Problem:** [research/problem.md](research/problem.md) (Adams / Pollack). In **every** pure type system `(S, Ax, Ru)`, can every finite ordinary derivation be transformed into a derivation of the same judgment where all type expansions wait until the last step (historical EP)?
- **YES** requires a general derivation-transformation theorem valid for all `(S, Ax, Ru)` (including non-functional, non-normalizing PTSs).
- **NO** requires one concrete PTS `(S, Ax, Ru)` and one derivable judgment `Gamma |- M : T` with a proof that no EP derivation exists.

## Earlier routes before the counterexample

1. **Route A (NO — Automated counterexample search over non-normalizing / non-functional PTSs):**
   - Earlier work (`C104`, `C106`, `C107`) showed that under `Six`, any counterexample must involve non-normalizing types/terms, and reduces to comparing a closed predicate on two operators differing by one identity redex.
   - **Bottleneck:** Build fast computational search (`experiments/` — SAT/SMT/BFS/enumerator) over small non-functional PTSs (`|S| <= 4`, cyclic `Ax`/`Ru`) and small non-normalizing terms (`Omega`, fixed-point combinators, self-application) to hunt directly for a concrete counterexample.
2. **Route B (YES — Single global proof bypassing round-by-round casework):**
   - Look for a structural proof of historical EP for all PTSs via standardization, parallel developments, subject reduction / confluence of annotated terms, or a logical relation on derivations — rather than peeling off `C092/C100` round-6 special cases one by one.
   - **Bottleneck:** Handle conversion steps inside non-normalizing type annotations and non-functional sort assignments uniformly (e.g. via a global measure or annotated reduction system).
3. **Route C (Clean-room strategist & literature/gap audit):**
   - Fresh-context strategy pass reading only `research/problem.md` + known Pollack/Adams/van Benthem Jutting barriers to find whether EP is equivalent to a known undecidable/false property of non-functional PTSs or follows from a standard rewriting lemma.
   - **Bottleneck:** Avoid getting pulled back into Issue #122 micro-variants.

## Key established facts & killed canyons
- Historical EP reduces to changing a single fixed declaration `J' -> J` with one contraction ([C106](research/claims/C106.md)) and to a closed-predicate comparison ([C107](research/claims/C107.md)).
- Under `Six`, any failing subject/declaration must be non-normalizing ([C104](research/claims/C104.md), [C106](research/claims/C106.md)).
- **Killed canyon (do not extend further without a global closure):** Round-by-round normal-form/sixth-round case splits (`C094-C114`, Issue #122) accumulated 140 approaches and 26 mini-papers with only 1 computational experiment and no convergence on the non-normalizing case.

## Archive
- Full historical claim log (302 lines): [notes/2026-12-14-state-archive.md](notes/2026-12-14-state-archive.md)
- Registry index: [research/INDEX.md](research/INDEX.md)
