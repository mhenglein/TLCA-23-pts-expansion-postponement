import Lean.Environment

open Lean

/-- Read the same compiled import closure as LeanChecker.replayFromFresh.
    No proof source imports this command. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for name in args do
    let env ← importModules #[{ module := name.toName }] {}
    for m in env.header.moduleNames do
      IO.println s!"imported {m}"
