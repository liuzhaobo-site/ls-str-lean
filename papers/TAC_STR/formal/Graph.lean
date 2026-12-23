import Lean
import AllHistory
import TAC

open Lean Elab Command
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if ["Paper","LegacyPaper002","Common","TAC"].contains mod.getRoot.toString then
      for c in data.constants do
        let ds := c.getUsedConstantsAsSet.toList.map (·.toString)
        IO.println (String.intercalate "\t" ("EDGE" :: mod.toString :: c.name.toString :: ds))
