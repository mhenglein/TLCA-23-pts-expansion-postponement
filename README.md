# TLCA 23 · Expansion postponement in pure type systems

Can every typing derivation postpone all expansions to a single final step, while keeping the same context, term and type?

**No, under the traditional abstraction rule.** In the one-sort system with ★ : ★ and product rule (★, ★, ★), a closed product has ordinary type ★. Neither the product nor any of its β-reducts has any type using reduction alone. Even a final expansion requires such a typing.

**[Read the paper (PDF)](output/pdf/paired-return.pdf)** · [LaTeX source](paper/paired-return.tex) · [Proof outline](notes/2026-12-16-independent-test-of-the-paired-return.md) · [Shorter witness](notes/paired-return-short.md)

## Why the counterexample works

Six β-contractions turn a well-typed product into the counterexample. Ordinary typing survives. In a reduction-only derivation, the [abstraction rule](formal/FrontierResearch/Rules.lean#L76-L77) would require a proof that the function type has a sort. Following that premise repeatedly would give an infinite sequence of strictly smaller derivations. No finite proof can contain such a sequence.

This answers [Poll’s Problem 5](https://kar.kent.ac.uk/21695/1/expansion_postponement_for_normalising_poll.pdf#page=4) for arbitrary systems. The [exact question](research/problem.md) distinguishes the historical conjecture from the reversed arrow on the TLCA sheet. Results using other abstraction rules or normalization hypotheses have different scopes. The [literature survey](notes/paired-return-prior-work.md) covers Song’s criterion and related results. We welcome independent review and make no claim of priority.

## Verify the counterexample

Run these commands from the repository root with Python 3.12 and [Lean 4.33.1](formal/lean-toolchain) on your PATH.

```sh
LEAN_NUM_THREADS=1 python3.12 -B experiments/paired-return-independent/replay.py
LEAN_NUM_THREADS=1 python3.12 -B experiments/paired-return-short/probe.py
```

The first command checks the closed product and the refutation of the universal statement. The second checks the shorter two-lambda witness. Each rebuilds ten imports in a temporary directory. Expect seven axiom reports for the product and three for the shorter witness, each listing only `propext` and `Quot.sound`. See the [paper review and hashes](reviews/paired-return-paper.md) and [certificate comparison](reviews/paired-return-simplification.md).

## Reproduce the checks

Run `python3.12 -B scripts/check.py` for repository checks. The [fresh-clone procedure](docs/reproduction.md#fresh-clone-reproduction) also runs a bounded search that reports `UNKNOWN`, so its overall receipt says `INCONCLUSIVE` even when the checks pass. The two Lean commands above verify the counterexamples directly.

## Working papers

The [research guide](docs/research-guide.md) collects the [26 earlier papers](docs/research-guide.md#working-papers), supporting results and experiments. See the [paper index and build instructions](paper/README.md), [historical audit](reviews/paired-return-audit.md) and [branch archive](docs/branch-audit.md).
