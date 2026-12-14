import Lean
import Recovery
import Examples
import ReflectionBoundary

open Lean

-- Read compiled module inventories, so private and generated declarations are
-- included. collectAxioms follows each declaration's transitive dependencies.
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  let mut total := 0
  for moduleName in [`Recovery, `Examples, `ReflectionBoundary] do
    let some idx := env.getModuleIdx? moduleName
      | throwError "Missing audited module: {moduleName}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then
      throwError "Empty audited module: {moduleName}"
    for name in names do
      let axioms ← collectAxioms name
      IO.println s!"{name} depends on axioms: {axioms.toList}"
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "Unexpected axiom {axiomName} used by {name}"
    total := total + names.size
    IO.println s!"Audited {names.size} declarations in {moduleName}"
  IO.println s!"PASS: audited all {total} new declarations"
