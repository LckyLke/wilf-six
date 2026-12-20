module

public import Wilf.Six.Charge.Matches
public import Wilf.Six.Charge.Verified.Page20
public import Wilf.Six.Charge.Verified.Page22
public import Wilf.Six.Charge.Verified.Page24
public import Wilf.Six.Charge.Verified.Page25
public import Wilf.Six.Charge.Verified.Page26
public import Wilf.Six.Charge.Verified.Page27
public import Wilf.Six.Charge.Verified.Page28

/-! Assemble all checked records in their original order. -/

@[expose] public section
namespace Wilf.Six.Charge.Grid

def Checked : List ((List Entry × List Frame) × List Packet) → Prop
  | [] => True
  | t::ts => Complete (bind t.1.1 t.1.2 t.2) ∧ Checked ts

theorem Checked.get {ts : List ((List Entry × List Frame) × List Packet)}
    (hc : Checked ts) {t} (ht : t ∈ ts) : Complete (bind t.1.1 t.1.2 t.2) := by
  induction ts with
  | nil => simp at ht
  | cons _ _ ih =>
    rw [Checked] at hc
    rcases List.mem_cons.mp ht with rfl|hs
    · exact hc.1
    · exact ih hc.2 hs

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem all_checked : Checked (tables.zip books) :=
  ⟨page0,page1,page2,page3,page4,page5,page6,page7,page8,page9,
   page10,page11,page12,page13,page14,page15,page16,page17,page18,page19,
   page20,page21,page22,page23,page24,page25,page26,page27,page28,True.intro⟩

theorem all_done : ∀ r ∈ records, Done r := by
  intro r hr
  obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp hr
  exact (all_checked.get ht).get hr

/-- The original comparison, as a proved Boolean equality with no assumptions. -/
theorem scan_verified : records.all Scan.check = true := all_scalar_of all_done

theorem certified : StatementCheck.Plain 6 := of_complete all_done

end Wilf.Six.Charge.Grid
