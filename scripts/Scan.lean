module

public import Wilf.Six.Charge.Evaluate
meta import Wilf.Six.Charge.Evaluate

/-!
Run the actual Lean Boolean on the proposed plans. Exits unsuccessfully
on any failed comparison. This command never adds a declaration to the
proof library. Evaluation is separate from kernel reduction.
-/

open Wilf.Six.Charge

public def main (args : List String) : IO Unit := do
  let start := (args[0]?.getD "0").toNat!
  let count := (args[1]?.getD "568").toNat!
  if count = 0 || start + count > records.length then
    throw <| IO.userError "Requested range is outside the list"
  let now ← IO.monoMsNow
  let mut tasks := #[]
  for r in (records.drop start).take count do
    tasks := tasks.push (Task.spawn fun _ => Scan.run r)
  let mut i := start
  for t in tasks do
    let ok := t.get
    unless ok do throw <| IO.userError s!"Local test failed at record {i}"
    i := i+1
    if i % 10 == 0 || i == start + count then
      let elapsed := (← IO.monoMsNow) - now
      IO.println s!"Passed {i-start} of {count} in {elapsed} ms"
      (← IO.getStdout).flush
  IO.println s!"All {count} evaluations returned true."
