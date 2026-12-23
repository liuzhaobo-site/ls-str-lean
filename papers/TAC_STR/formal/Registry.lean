import Lean
import AllHistory
open Lean Elab Command
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let lines := (← IO.FS.readFile "History.lean").splitOn "\n"
  let mut state : CollectAxioms.State := {}
  let mut count := 0
  for l in lines do
    if l.startsWith "#audit_theorem " then
      let n := (l.drop 15).toName
      let some (.thmInfo _) := env.find? n | throwError "Expected theorem {n}"
      let (_, s) := ((CollectAxioms.collect n).run env).run state
      state := s
      count := count + 1
  unless count == 3779 do throwError "Unexpected count {count}"
  for a in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do throwError "Unapproved dependency {a}"
  logInfo m!"Theorems {count}, union of transitive axioms {state.axioms}"
