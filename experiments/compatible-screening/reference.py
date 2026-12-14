"""Independent finite oracles for the compatible-specification screen.

This module does not import the production closure or certificate checker.
``classify`` enumerates all closed relations on at most three sorts and
intersects them. ``classify_two_sort`` instead uses the two-sort theorem in
``two-sort-classification.md``. Neither procedure decides historical EP.

Results use the original string labels. ``at_domain`` contains ordered pairs
``(result_sort, domain_sort)``; ``obstructions`` contains ordered pairs of
complete rule triples, with the old R rule first and desired D rule second.
"""

from itertools import product


def _read(spec: dict) -> tuple[tuple[str, ...], set[tuple[str, str]], set[tuple[str, str, str]]]:
    """Read a raw finite specification without relying on production parsing."""
    if not isinstance(spec, dict):
        raise ValueError("a specification must be a dictionary")
    sorts = spec.get("sorts")
    if not isinstance(sorts, list) or any(not isinstance(s, str) for s in sorts):
        raise ValueError("sorts must be a list of string labels")
    if len(set(sorts)) != len(sorts):
        raise ValueError("sort labels must be distinct")
    labels = set(sorts)

    def relation(key: str, arity: int) -> set[tuple[str, ...]]:
        entries = spec.get(key)
        if not isinstance(entries, list):
            raise ValueError(f"{key} must be a list")
        parsed = set()
        for entry in entries:
            if not isinstance(entry, (list, tuple)) or len(entry) != arity:
                raise ValueError(f"each {key} entry must have arity {arity}")
            if any(not isinstance(s, str) or s not in labels for s in entry):
                raise ValueError(f"{key} entries must use declared string labels")
            parsed.add(tuple(entry))
        return parsed

    return tuple(sorts), relation("axioms", 2), relation("rules", 3)


def _functional(axioms: set, rules: set) -> bool:
    return all(a != b or p == q for a, p in axioms for b, q in axioms) and all(
        (i, j) != (k, l) or p == q
        for i, j, p in rules
        for k, l, q in rules
    )


def _at_domain(sorts: tuple, axioms: set, rules: set) -> set:
    return {(p, i) for p, j in axioms for i, k, _ in rules if j == k}


def classify(spec: dict) -> dict:
    """Classify at most three sorts by exhaustive closed-relation semantics.

    Every candidate contains the diagonal and all common-axiom pairs. A
    candidate survives exactly when every relevant pair of product rules has
    its output pair in the candidate. Their intersection is the least closed
    relation. This is model enumeration, not an iterative closure algorithm.
    """
    sorts, axioms, rules = _read(spec)
    if len(sorts) > 3:
        raise ValueError("the exhaustive relation oracle supports at most three sorts")
    universe = set(product(sorts, repeat=2))
    required = {(s, s) for s in sorts} | {
        (p, q) for a, p in axioms for b, q in axioms if a == b
    }
    optional = sorted(universe - required)
    joint = set(universe)
    closed_models = 0
    for choices in product((False, True), repeat=len(optional)):
        candidate = required | {pair for pair, keep in zip(optional, choices) if keep}
        if all(
            (i, k) not in candidate
            or (j, l) not in candidate
            or (p, q) in candidate
            for i, j, p in rules
            for k, l, q in rules
        ):
            joint.intersection_update(candidate)
            closed_models += 1
    # The universal relation is always closed, including on zero sorts.
    assert closed_models > 0
    at_domain = _at_domain(sorts, axioms, rules)
    twin = {
        (p, q)
        for p, q in joint
        if any(
            (p, i) in at_domain and (q, k) in at_domain and (i, k) in joint
            for i, k in universe
        )
    }
    obstructions = set()
    for left in rules:
        i, j, _ = left
        for right in rules:
            k, l, q = right
            if (i, k) not in joint or (j, l) not in joint:
                continue
            allowed_first = {i} if (i, k) in twin else {i, k}
            allowed_second = {j} if (j, l) in twin else {j, l}
            if not any((s, t, q) in rules for s in allowed_first for t in allowed_second):
                obstructions.add((left, right))
    return {
        "joint": joint,
        "at_domain": at_domain,
        "twin": twin,
        "functional": _functional(axioms, rules),
        "separated": all(p == q for p, q in twin),
        "compatible": not obstructions,
        "obstructions": obstructions,
    }


def classify_two_sort(spec: dict) -> dict:
    """Use the closed-form two-sort classification, without relation iteration.

    Joint is diagonal exactly for functional specifications, and otherwise
    universal. In the latter case Twin is the square of the active-sort set.
    If both sorts are active, Compatible says precisely that all nonempty
    product-input cells have identical output sets. Otherwise it always holds.
    """
    sorts, axioms, rules = _read(spec)
    if len(sorts) != 2:
        raise ValueError("the two-sort oracle requires exactly two sorts")
    axiom_outputs = {p: {q for a, q in axioms if a == p} for p in sorts}
    rule_outputs = {
        (i, j): {q for a, b, q in rules if (a, b) == (i, j)}
        for i, j in product(sorts, repeat=2)
    }
    functional = all(len(v) <= 1 for v in axiom_outputs.values()) and all(
        len(v) <= 1 for v in rule_outputs.values()
    )
    joint = {(s, s) for s in sorts} if functional else set(product(sorts, repeat=2))
    at_domain = {
        (p, i)
        for p, i in product(sorts, repeat=2)
        if any(rule_outputs[(i, j)] for j in axiom_outputs[p])
    }
    active = {p for p in sorts if any((p, i) in at_domain for i in sorts)}
    if functional:
        twin = {(p, p) for p in active}
    else:
        twin = set(product(active, repeat=2))
    separated = functional or len(active) < 2
    profiles = {frozenset(v) for v in rule_outputs.values() if v}
    compatible = separated or len(profiles) <= 1
    # In the only remaining case every input choice is forced to its old sort.
    obstructions = set() if separated else {
        (left, right)
        for left in rules
        for right in rules
        if right[2] not in rule_outputs[left[:2]]
    }
    assert compatible == (not obstructions)
    return {
        "joint": joint,
        "at_domain": at_domain,
        "twin": twin,
        "functional": functional,
        "separated": separated,
        "compatible": compatible,
        "obstructions": obstructions,
    }
