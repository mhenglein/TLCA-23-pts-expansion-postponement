# Check the rule comparison

Use Lean 4.33.1 with Lake and Python 3.11 or later. No additional Lean packages are needed. From the repository root run

```sh
python3.12 scripts/check_formal.py
```

The checker compares the actual axiom sets to [the inventory](audit.json) and runs leanchecker on each named module. The declarations in this comparison use no axioms.

[Rules](FrontierResearch/Rules.lean) defines the two typing relations and the two possible final steps. [The witness](FrontierResearch.lean) proves separation. EP itself is a proposition, still open here.

## Historical rule

[Beta](FrontierResearch/Beta.lean) proves the raw confluence and substitution facts. [Regular](FrontierResearch/Regular.lean) proves ordinary type correctness. [Repair](FrontierResearch/Repair.lean) proves EP equivalent to Match for each specification. Match itself remains open. The positive direction supplies the sort derivation for the unique allowed final expansion.

The audit for confluence, ordinary regularity, the criterion and the sufficient condition reports exactly propext and Quot.sound. Extracting a counterexample from failure also uses Classical.choice. No nonstandard axioms are allowed.
