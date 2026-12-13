"""Pin the follow-up statements and run the existing scoped checker in isolation."""
from hashlib import sha256
import importlib.util
import json
from pathlib import Path


HERE = Path(__file__).resolve()
SPEC = importlib.util.spec_from_file_location("scoped", HERE.parents[1] / "check.py")
scoped = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(scoped)
scoped.FOLDER /= "LossChain"
scoped.PREFIX += "LossChain."
scoped.ENTRY = scoped.PREFIX + "Normal"
scoped.SIGNATURES = "1e4638ba02c6d29c5ed2e5c8cc870c0bf284961ff5e1ac3548f183f455def456"
scoped.GROUPS = {
    "": """
        Approx.refl Approx.lower Shape.book Shape.fails Later.refl eraseMark Coat.erase
        Shape.flip painted Shape.head Shape.uses Shape.wrap Shape.hit Coat.identity
        Coat.direct Coat.wrap Tower.approx
    """,
    "propext": "without",
    "propext Quot.sound": """
        Approx.sub Approx.inst budget inhabit close eraseLoss eraseRun Shut.renames Later.sub
        Later.inst Later.head Shut.noUse Shut.noWrap Shut.noHit Shut.notVarArg Later.uses
        Later.wrap early SplitChild child fnNext checkFn checked markerControl quietSub Coat.ren
        Coat.sub Later.hit Later.book Later.covered trials coverage blocked Coat.inst Coat.head
        Coat.ready Coat.supply finiteFailure Tower.expansion
    """,
    "propext Classical.choice Quot.sound": """
        construct closedTarget oneEdge universal twoUnfoldings unique behavior fixed singleRedex
        controlTower normalized simpleTarget freeRecord inputRecord finiteRuns follow translate
        tail sameContext somewhere Tower.one Tower.obstruction
    """,
}


def check():
    result = scoped.check()
    result["sha256"][str(HERE.relative_to(scoped.ROOT))] = sha256(HERE.read_bytes()).hexdigest()
    return result


if __name__ == "__main__":
    print(json.dumps(check(), indent=2, sort_keys=True))
