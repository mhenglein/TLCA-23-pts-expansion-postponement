# Review of the finite Compatible screen

Session: compatible-screening-20261214. Base:
`ea6ef3fa6c24fd7a97c5da94fd03d8e18a344ac5`.
[Claim and handoff](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/123).

## Independent mathematical reading

A separate reader developed [the reference algorithms and two-sort proof](../experiments/compatible-screening/two-sort-classification.md)
without importing the production closure or verifier. The reader checked
all 4,096 two-sort tables against both reference algorithms and supplied
the nontransitive, mixed-choice and ordered-pair controls. The two-sort
counts also have an independent finite-arithmetic derivation.

The integrating reader checked that the closed-model intersection gives
the least relation, that functionality is equivalent to diagonal Joint
only in the two-sort statement, and that the nonseparated case forces the
old input in each Pick. Quantification is over ordered pairs of rules.
Empty output cells impose no obligations. No result here identifies a
typing counterexample.

## Independent implementation and adversarial review

A second reader wrote [17 tests](../experiments/compatible-screening/test_screen.py)
in a separate file and read the verifier against the Lean constructors.
All 4,096 two-sort outputs are compared field-for-field with both reference
methods, including full obstruction sets, and each certificate is verified.

Additional checks cover all five empty/one-sort cases, the published
strictness examples, multistage product closure, nontransitivity, the
second-input orientation of AtDomain, mixed Pick choices, directional
obstructions, canonicalization and command-line failures. There are 21
certificate-rejection scenarios: 19 changes to positive evidence, a
fabricated repair for a negative case and an illegal forward reference.
Alternative valid witnesses are accepted. No substantive discrepancy was
found in this reading.

## Reproduction commands

From the repository root, with Python 3.12:

```sh
python3 -B -m unittest discover -s experiments/compatible-screening -p test_screen.py -v
python3 experiments/compatible-screening/enumerate.py --output /tmp/compatible-enumeration
python3 scripts/check.py
git diff --check
```

All 17 standalone tests and all 38 repository tests passed, as did the
enumeration, local link check, registry check and whitespace check. The exact final committed
revision, clean reproduction receipt and public branch are recorded in the
issue handoff. Regeneration must match every stored JSON file byte-for-byte;
the summary hashes the executable checks, fixtures and defining Lean files.
The diagnostic remains standalone and is not run implicitly by the shared
experiment manifest.

## Status interpretation

Finite predicate/certificate checks: **PASS**.
Exhaustive two-sort classification: **PASS**.
Historical EP: **UNKNOWN**.
New Lean build or kernel replay: **NOT RUN**; no Lean source was modified
and the pinned Lean toolchain is unavailable in this contributor environment.
The finite results rely on the released supplement's existing theorem and
the explicitly reviewed Python interpretation of its signature predicates.
