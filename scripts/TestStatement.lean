module

public import Lean
meta import Lean

/-! Compare the declared types in two separately imported environments.
The proof is checked by the library build and the axiom audit. -/

open Lean

private def target : Name := `Wilf.wilf_six_plain

private def getTarget (mod : Name) : IO ConstantInfo := do
  let env ← importModules #[{ module := mod }] {} (level := .exported)
  if mod == `Solution && env.header.moduleNames.contains `Challenge then
    throw <| IO.userError "The solution imports the challenge"
  if mod == `Challenge && env.header.moduleNames.any (fun n => n.getRoot == `Wilf) then
    throw <| IO.userError "The challenge imports the project"
  let some info := env.find? target
    | throw <| IO.userError s!"Missing theorem {target} in {mod}"
  return info

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let statement ← getTarget `Challenge
  let proof ← getTarget `Solution
  unless statement.levelParams == proof.levelParams && statement.type.equal proof.type do
    throw <| IO.userError "The declared types differ"
  IO.println s!"{target} has identical types in Challenge and Solution, including binder names."
