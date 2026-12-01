import Gardner
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count := 0
  for (name, info) in env.constants.toList do
    unless info matches .thmInfo _ do continue
    unless (`Gardner).isPrefixOf (privateToUserName name) do continue
    let deps ← collectAxioms name
    for dep in deps do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "{name} depends on {dep}"
    count := count + 1
  if count == 0 then throwError "No Gardner theorems found"
  logInfo m!"Checked axiom dependencies of {count} Gardner theorems"
