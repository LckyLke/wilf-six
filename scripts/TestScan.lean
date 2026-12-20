module

public import Wilf.Six.Charge.Evaluate
meta import Wilf.Six.Charge.Evaluate
open Wilf.Six.Charge
public def main : IO Unit := do
  let some ((e,f),c) := records.head? | throw (IO.userError "missing first record")
  let r : Record := ((e,f),c)
  unless Scan.run r do throw (IO.userError "positive control failed")
  IO.println "First record passes."
  let heavy : Record := (({e with mass := e.mass + 10^18},f),c)
  if Scan.run heavy then throw (IO.userError "large mass accepted")
  IO.println "Increasing the mass coefficient by 10^18 is rejected."
  let blank : Record := ((e,f),{c with index := 0, terms := []})
  if Scan.run blank then throw (IO.userError "empty plan accepted")
  IO.println "Clearing all the rates and vertex terms is rejected."
