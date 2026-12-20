module

public import Wilf.Six.Charge.Magnitude

/-!
The second comparison target only needs the sign bits of two integers
for each admissible support and missing set. Each integer encodes all
six heights and 128 lengths. The magnitude obligation is discharged
once for the complete book of proposed witnesses.
-/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Lanes
open Scan Orbits Sumset

def signCheck (r : Record) (X M : Letters) (top : Bool) :=
  nonnegative 768 (word 768 (margin r.1.1 r.1.2 r.2 X M top))

def packed (r : Record) : Bool :=
  let U := support r.1.1
  loop 0 32 fun x =>
    let X := letters x
    !(decide (X ∈ U)) ||
    loop 0 32 fun m =>
      let M := letters m
      !(decide (added X M ⊆ links U X)) ||
        (signCheck r X M false && signCheck r X M true)

theorem packed_ok (r : Record) (hr : r ∈ records) (ht : packed r = true) : Batches r := by
  obtain ⟨⟨E,f⟩,C⟩ := r
  intro X hx M hm top
  refine ⟨margins_bounded hr X M top,?_⟩
  have ha := loop_ok ht (i := mask X) (by omega) (mask_lt X)
  simp only [letters_mask,hx,decide_true,Bool.not_true,Bool.false_or] at ha
  have hb := loop_ok ha (i := mask M) (by omega) (mask_lt M)
  simp only [letters_mask,hm,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hb
  cases top
  · exact hb.1
  · exact hb.2

theorem six_of_packed (h : records.all packed = true) : StatementCheck.Plain 6 :=
  six_of_batches fun r hr => packed_ok r hr (List.all_eq_true.mp h r hr)

end Wilf.Six.Charge.Lanes
