module

public import Wilf.Six.Charge.Complete

/-! The first record and the tail also follow separately from the checked grid. -/

@[expose] public section
namespace Wilf.Six.Charge.Scan

set_option maxRecDepth 8192

theorem split_verified : check firstRecord = true ∧ records.tail.all check = true := by
  have he := Grid.scan_verified
  change (firstRecord :: records.tail).all check = true at he
  rw [List.all_cons,Bool.and_eq_true] at he
  exact he

theorem first_checked : check firstRecord = true := split_verified.1

theorem tail_checked : records.tail.all check = true := split_verified.2

theorem six_of_tail (h : records.tail.all check = true) : StatementCheck.Plain 6 := by
  apply six_of_scan
  change (firstRecord :: records.tail).all check = true
  rw [List.all_cons,first_checked,h]
  rfl

end Wilf.Six.Charge.Scan
