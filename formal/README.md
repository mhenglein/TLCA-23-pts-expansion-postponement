# Check the rule comparison

Use Lean 4.33.1 with Lake and Python 3.11 or later. No additional Lean packages are needed. From the repository root run

```sh
python3.12 scripts/check_formal.py
```

The checker compares the actual axiom sets to [the inventory](audit.json) and runs leanchecker on each named module. The declarations in this comparison use no axioms.

[Rules](FrontierResearch/Rules.lean) defines the two typing relations and the two possible final steps. [The witness](FrontierResearch.lean) proves separation. EP itself is a proposition, still open here.
