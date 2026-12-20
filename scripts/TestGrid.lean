module

public import Wilf.Six.Charge.Sound

/-! Regression tests for the packed checker. Each uses the Lean kernel.
The original prices must pass. Two corrupted inputs must be rejected. -/

open Wilf.Six Wilf.Six.Charge

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
set_option Elab.async false

private def passed (r : Record) := Sumset.loop 0 32 (Grid.inspect r)

private def increased : Record :=
  let ((e,f),c) := Scan.firstRecord
  (({e with mass := e.mass + 10^18},f),c)

private def cleared : Record :=
  let ((e,f),c) := Scan.firstRecord
  ((e,f),{c with index := 0, terms := []})

example : passed Scan.firstRecord = true := by decide +kernel
example : passed increased = false := by decide +kernel
example : passed cleared = false := by decide +kernel
