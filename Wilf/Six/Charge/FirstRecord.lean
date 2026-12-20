module

public import Wilf.Six.Charge.Blocks

/-!
The first complete record of the scalar check, including all its
supports and missing sets. This is a kernel proof, independent of the
Lean evaluator. The theorem at the end isolates the remaining records.
-/

@[expose] public section
namespace Wilf.Six.Charge.Scan
open Orbits

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem part1_0 : block firstRecord 1 0 = true := by decide +kernel
private theorem part1_1 : block firstRecord 1 1 = true := by decide +kernel
private theorem part1_2 : block firstRecord 1 2 = true := by decide +kernel
private theorem part1_3 : block firstRecord 1 3 = true := by decide +kernel
private theorem part1_4 : block firstRecord 1 4 = true := by decide +kernel
private theorem part1_5 : block firstRecord 1 5 = true := by decide +kernel
private theorem part1_6 : block firstRecord 1 6 = true := by decide +kernel
private theorem part1_7 : block firstRecord 1 7 = true := by decide +kernel

private theorem support1 : ∀ b < 8, block firstRecord 1 b = true :=
  eight (g := block firstRecord 1)
    part1_0 part1_1 part1_2 part1_3 part1_4 part1_5 part1_6 part1_7

private theorem part2_0 : block firstRecord 2 0 = true := by decide +kernel
private theorem part2_1 : block firstRecord 2 1 = true := by decide +kernel
private theorem part2_2 : block firstRecord 2 2 = true := by decide +kernel
private theorem part2_3 : block firstRecord 2 3 = true := by decide +kernel
private theorem part2_4 : block firstRecord 2 4 = true := by decide +kernel
private theorem part2_5 : block firstRecord 2 5 = true := by decide +kernel
private theorem part2_6 : block firstRecord 2 6 = true := by decide +kernel
private theorem part2_7 : block firstRecord 2 7 = true := by decide +kernel

private theorem support2 : ∀ b < 8, block firstRecord 2 b = true :=
  eight (g := block firstRecord 2)
    part2_0 part2_1 part2_2 part2_3 part2_4 part2_5 part2_6 part2_7

private theorem part4_0 : block firstRecord 4 0 = true := by decide +kernel
private theorem part4_1 : block firstRecord 4 1 = true := by decide +kernel
private theorem part4_2 : block firstRecord 4 2 = true := by decide +kernel
private theorem part4_3 : block firstRecord 4 3 = true := by decide +kernel
private theorem part4_4 : block firstRecord 4 4 = true := by decide +kernel
private theorem part4_5 : block firstRecord 4 5 = true := by decide +kernel
private theorem part4_6 : block firstRecord 4 6 = true := by decide +kernel
private theorem part4_7 : block firstRecord 4 7 = true := by decide +kernel

private theorem support4 : ∀ b < 8, block firstRecord 4 b = true :=
  eight (g := block firstRecord 4)
    part4_0 part4_1 part4_2 part4_3 part4_4 part4_5 part4_6 part4_7

private theorem part8_0 : block firstRecord 8 0 = true := by decide +kernel
private theorem part8_1 : block firstRecord 8 1 = true := by decide +kernel
private theorem part8_2 : block firstRecord 8 2 = true := by decide +kernel
private theorem part8_3 : block firstRecord 8 3 = true := by decide +kernel
private theorem part8_4 : block firstRecord 8 4 = true := by decide +kernel
private theorem part8_5 : block firstRecord 8 5 = true := by decide +kernel
private theorem part8_6 : block firstRecord 8 6 = true := by decide +kernel
private theorem part8_7 : block firstRecord 8 7 = true := by decide +kernel

private theorem support8 : ∀ b < 8, block firstRecord 8 b = true :=
  eight (g := block firstRecord 8)
    part8_0 part8_1 part8_2 part8_3 part8_4 part8_5 part8_6 part8_7

private theorem part12_0 : block firstRecord 12 0 = true := by decide +kernel
private theorem part12_1 : block firstRecord 12 1 = true := by decide +kernel
private theorem part12_2 : block firstRecord 12 2 = true := by decide +kernel
private theorem part12_3 : block firstRecord 12 3 = true := by decide +kernel
private theorem part12_4 : block firstRecord 12 4 = true := by decide +kernel
private theorem part12_5 : block firstRecord 12 5 = true := by decide +kernel
private theorem part12_6 : block firstRecord 12 6 = true := by decide +kernel
private theorem part12_7 : block firstRecord 12 7 = true := by decide +kernel

private theorem support12 : ∀ b < 8, block firstRecord 12 b = true :=
  eight (g := block firstRecord 12)
    part12_0 part12_1 part12_2 part12_3 part12_4 part12_5 part12_6 part12_7

private theorem part16_0 : block firstRecord 16 0 = true := by decide +kernel
private theorem part16_1 : block firstRecord 16 1 = true := by decide +kernel
private theorem part16_2 : block firstRecord 16 2 = true := by decide +kernel
private theorem part16_3 : block firstRecord 16 3 = true := by decide +kernel
private theorem part16_4 : block firstRecord 16 4 = true := by decide +kernel
private theorem part16_5 : block firstRecord 16 5 = true := by decide +kernel
private theorem part16_6 : block firstRecord 16 6 = true := by decide +kernel
private theorem part16_7 : block firstRecord 16 7 = true := by decide +kernel

private theorem support16 : ∀ b < 8, block firstRecord 16 b = true :=
  eight (g := block firstRecord 16)
    part16_0 part16_1 part16_2 part16_3 part16_4 part16_5 part16_6 part16_7

private theorem part20_0 : block firstRecord 20 0 = true := by decide +kernel
private theorem part20_1 : block firstRecord 20 1 = true := by decide +kernel
private theorem part20_2 : block firstRecord 20 2 = true := by decide +kernel
private theorem part20_3 : block firstRecord 20 3 = true := by decide +kernel
private theorem part20_4 : block firstRecord 20 4 = true := by decide +kernel
private theorem part20_5 : block firstRecord 20 5 = true := by decide +kernel
private theorem part20_6 : block firstRecord 20 6 = true := by decide +kernel
private theorem part20_7 : block firstRecord 20 7 = true := by decide +kernel

private theorem support20 : ∀ b < 8, block firstRecord 20 b = true :=
  eight (g := block firstRecord 20)
    part20_0 part20_1 part20_2 part20_3 part20_4 part20_5 part20_6 part20_7

private theorem part24_0 : block firstRecord 24 0 = true := by decide +kernel
private theorem part24_1 : block firstRecord 24 1 = true := by decide +kernel
private theorem part24_2 : block firstRecord 24 2 = true := by decide +kernel
private theorem part24_3 : block firstRecord 24 3 = true := by decide +kernel
private theorem part24_4 : block firstRecord 24 4 = true := by decide +kernel
private theorem part24_5 : block firstRecord 24 5 = true := by decide +kernel
private theorem part24_6 : block firstRecord 24 6 = true := by decide +kernel
private theorem part24_7 : block firstRecord 24 7 = true := by decide +kernel

private theorem support24 : ∀ b < 8, block firstRecord 24 b = true :=
  eight (g := block firstRecord 24)
    part24_0 part24_1 part24_2 part24_3 part24_4 part24_5 part24_6 part24_7

private theorem part28_0 : block firstRecord 28 0 = true := by decide +kernel
private theorem part28_1 : block firstRecord 28 1 = true := by decide +kernel
private theorem part28_2 : block firstRecord 28 2 = true := by decide +kernel
private theorem part28_3 : block firstRecord 28 3 = true := by decide +kernel
private theorem part28_4 : block firstRecord 28 4 = true := by decide +kernel
private theorem part28_5 : block firstRecord 28 5 = true := by decide +kernel
private theorem part28_6 : block firstRecord 28 6 = true := by decide +kernel
private theorem part28_7 : block firstRecord 28 7 = true := by decide +kernel

private theorem support28 : ∀ b < 8, block firstRecord 28 b = true :=
  eight (g := block firstRecord 28)
    part28_0 part28_1 part28_2 part28_3 part28_4 part28_5 part28_6 part28_7

theorem first_checked : check firstRecord = true := by
  apply of_blocks (by decide +kernel)
  intro x hx hm
  have hh : x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8 ∨ x = 12 ∨
      x = 16 ∨ x = 20 ∨ x = 24 ∨ x = 28 := first_support ⟨x,hx⟩ hm
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact support1
  · exact support2
  · exact support4
  · exact support8
  · exact support12
  · exact support16
  · exact support20
  · exact support24
  · exact support28

theorem six_of_tail (h : records.tail.all check = true) : StatementCheck.Plain 6 := by
  apply six_of_scan
  change (firstRecord :: records.tail).all check = true
  rw [List.all_cons,first_checked,h]
  rfl

end Wilf.Six.Charge.Scan
