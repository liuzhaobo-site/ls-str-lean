import Lean
import TAC
import AllHistory
open Lean Elab Command
set_option maxHeartbeats 0
-- A structural encoding of the entire elaborated type, with shared nodes.
-- Node numbers follow first traversal, independent of memory addresses.
private def encode (e : Expr) : StateM (Std.HashMap Expr Nat × Array String) Nat := do
  if let some i := (← get).1[e]? then return i
  let node ← match e with
    | .bvar i => pure s!"b {i}"
    | .sort l => pure s!"s {reprStr l}"
    | .const n ls => pure s!"c {reprStr (n,ls)}"
    | .app f a => pure s!"a {← encode f} {← encode a}"
    | .forallE n t b bi => pure s!"p {reprStr (n,bi)} {← encode t} {← encode b}"
    | .lam n t b bi => pure s!"l {reprStr (n,bi)} {← encode t} {← encode b}"
    | .letE n t v b nd => pure s!"e {reprStr (n,nd)} {← encode t} {← encode v} {← encode b}"
    | .lit v => pure s!"v {reprStr v}"
    | .proj n i b => pure s!"j {reprStr n} {i} {← encode b}"
    | .mdata _ b => encode b >>= fun i => pure s!"m {i}"
    | _ => panic! "unexpected free variable"
  let (seen,nodes) ← get
  set (seen.insert e nodes.size,nodes.push node)
  return nodes.size
termination_by e
decreasing_by all_goals decreasing_tactic

run_cmd do
  let env ← getEnv
  for line in (← IO.FS.readFile "Audit.lean").splitOn "\n" do
    if line.startsWith "#proved " then
      let name := (line.drop 8).toName
      let some (.thmInfo t) := env.find? name | throwError "Missing theorem {name}"
      let (_,_,nodes) := (encode t.type).run (∅,#[])
      IO.println (Json.compress (toJson (name.toString, t.levelParams.map toString, nodes)))
