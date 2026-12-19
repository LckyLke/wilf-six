module

public import Wilf.Six.Segments

@[expose] public section

namespace Wilf.Six

/-- All coefficients are integers. The check covers lengths up to 21,
    with both increments for the tail. -/
def pairFew : Plan where
  kind := 2
  x := fun j =>
    if j = 1 then (87500) else
    if j = 2 then (62500) else
    if j = 3 then (62500) else
    if j = 4 then (62500) else
    if j = 5 then (62500) else
    if j = 6 then (62500) else
    if j = 7 then (62500) else 0
  mass := 6902250000
  letters := -18750000000
  axes := 14500000000
  shift := 0
  rank := 0
  step := 0
  L := fun s =>
    if s = 1 then (-19500000000) else 0
  P := fun s =>
    if s = 1 then (100) else
    if s = 2 then (12250000100) else
    if s = 3 then (100) else
    if s = 4 then (100) else
    if s = 5 then (100) else 0
  Z := fun s j =>
    if s = 1 then (if j = 1 then (100) else
    if j = 2 then (100) else
    if j = 3 then (100) else 0) else
    if s = 2 then (if j = 1 then (100) else
    if j = 2 then (100) else
    if j = 3 then (100) else 0) else
    if s = 3 then (if j = 1 then (100) else
    if j = 2 then (100) else
    if j = 3 then (100) else 0) else
    if s = 4 then (if j = 1 then (100) else
    if j = 2 then (100) else
    if j = 3 then (100) else 0) else
    if s = 5 then (if j = 1 then (100) else
    if j = 2 then (100) else
    if j = 3 then (100) else 0) else 0
  E := fun s q =>
    if s = 2 then (if q = 1 then (⟨-12250000000, 0, 0, 0⟩) else
      if q = 2 then (⟨12250000000, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  U := fun s q =>
    if s = 2 then (if q = 2 then (⟨-12250000000, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  bonus := fun s _ r =>
    if s = 1 ∧ r = 0 then (-30250000000) else 0
  target := -30250000000

set_option maxHeartbeats 80000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem pairFew_margin : pairFew.Margin 19 := by decide +kernel

private theorem test_1_1 : segment pairFew 1 1 = true := by decide +kernel
private theorem test_1_2 : segment pairFew 1 2 = true := by decide +kernel
private theorem test_1_3 : segment pairFew 1 3 = true := by decide +kernel
private theorem test_1_4 : segment pairFew 1 4 = true := by decide +kernel
private theorem test_1_5 : segment pairFew 1 5 = true := by decide +kernel
private theorem test_1_6 : segment pairFew 1 6 = true := by decide +kernel
private theorem test_1_7 : segment pairFew 1 7 = true := by decide +kernel
private theorem test_1_8 : segment pairFew 1 8 = true := by decide +kernel
private theorem test_1_9 : segment pairFew 1 9 = true := by decide +kernel
private theorem test_1_10 : segment pairFew 1 10 = true := by decide +kernel
private theorem test_1_11 : segment pairFew 1 11 = true := by decide +kernel
private theorem test_1_12 : segment pairFew 1 12 = true := by decide +kernel
private theorem test_1_13 : segment pairFew 1 13 = true := by decide +kernel
private theorem test_1_14 : segment pairFew 1 14 = true := by decide +kernel
private theorem test_1_15 : segment pairFew 1 15 = true := by decide +kernel
private theorem test_1_16 : segment pairFew 1 16 = true := by decide +kernel
private theorem test_1_17 : segment pairFew 1 17 = true := by decide +kernel
private theorem test_1_18 : segment pairFew 1 18 = true := by decide +kernel
private theorem test_1_19 : segment pairFew 1 19 = true := by decide +kernel
private theorem test_1_20 : segment pairFew 1 20 = true := by decide +kernel
private theorem test_1_21 : segment pairFew 1 21 = true := by decide +kernel
private theorem test_2_2 : segment pairFew 2 2 = true := by decide +kernel
private theorem test_2_3 : segment pairFew 2 3 = true := by decide +kernel
private theorem test_2_4 : segment pairFew 2 4 = true := by decide +kernel
private theorem test_2_5 : segment pairFew 2 5 = true := by decide +kernel
private theorem test_2_6 : segment pairFew 2 6 = true := by decide +kernel
private theorem test_2_7 : segment pairFew 2 7 = true := by decide +kernel
private theorem test_2_8 : segment pairFew 2 8 = true := by decide +kernel
private theorem test_2_9 : segment pairFew 2 9 = true := by decide +kernel
private theorem test_2_10 : segment pairFew 2 10 = true := by decide +kernel
private theorem test_2_11 : segment pairFew 2 11 = true := by decide +kernel
private theorem test_2_12 : segment pairFew 2 12 = true := by decide +kernel
private theorem test_2_13 : segment pairFew 2 13 = true := by decide +kernel
private theorem test_2_14 : segment pairFew 2 14 = true := by decide +kernel
private theorem test_2_15 : segment pairFew 2 15 = true := by decide +kernel
private theorem test_2_16 : segment pairFew 2 16 = true := by decide +kernel
private theorem test_2_17 : segment pairFew 2 17 = true := by decide +kernel
private theorem test_2_18 : segment pairFew 2 18 = true := by decide +kernel
private theorem test_2_19 : segment pairFew 2 19 = true := by decide +kernel
private theorem test_2_20 : segment pairFew 2 20 = true := by decide +kernel
private theorem test_2_21 : segment pairFew 2 21 = true := by decide +kernel
private theorem test_3_3 : segment pairFew 3 3 = true := by decide +kernel
private theorem test_3_4 : segment pairFew 3 4 = true := by decide +kernel
private theorem test_3_5 : segment pairFew 3 5 = true := by decide +kernel
private theorem test_3_6 : segment pairFew 3 6 = true := by decide +kernel
private theorem test_3_7 : segment pairFew 3 7 = true := by decide +kernel
private theorem test_3_8 : segment pairFew 3 8 = true := by decide +kernel
private theorem test_3_9 : segment pairFew 3 9 = true := by decide +kernel
private theorem test_3_10 : segment pairFew 3 10 = true := by decide +kernel
private theorem test_3_11 : segment pairFew 3 11 = true := by decide +kernel
private theorem test_3_12 : segment pairFew 3 12 = true := by decide +kernel
private theorem test_3_13 : segment pairFew 3 13 = true := by decide +kernel
private theorem test_3_14 : segment pairFew 3 14 = true := by decide +kernel
private theorem test_3_15 : segment pairFew 3 15 = true := by decide +kernel
private theorem test_3_16 : segment pairFew 3 16 = true := by decide +kernel
private theorem test_3_17 : segment pairFew 3 17 = true := by decide +kernel
private theorem test_3_18 : segment pairFew 3 18 = true := by decide +kernel
private theorem test_3_19 : segment pairFew 3 19 = true := by decide +kernel
private theorem test_3_20 : segment pairFew 3 20 = true := by decide +kernel
private theorem test_3_21 : segment pairFew 3 21 = true := by decide +kernel
private theorem test_4_4 : segment pairFew 4 4 = true := by decide +kernel
private theorem test_4_5 : segment pairFew 4 5 = true := by decide +kernel
private theorem test_4_6 : segment pairFew 4 6 = true := by decide +kernel
private theorem test_4_7 : segment pairFew 4 7 = true := by decide +kernel
private theorem test_4_8 : segment pairFew 4 8 = true := by decide +kernel
private theorem test_4_9 : segment pairFew 4 9 = true := by decide +kernel
private theorem test_4_10 : segment pairFew 4 10 = true := by decide +kernel
private theorem test_4_11 : segment pairFew 4 11 = true := by decide +kernel
private theorem test_4_12 : segment pairFew 4 12 = true := by decide +kernel
private theorem test_4_13 : segment pairFew 4 13 = true := by decide +kernel
private theorem test_4_14 : segment pairFew 4 14 = true := by decide +kernel
private theorem test_4_15 : segment pairFew 4 15 = true := by decide +kernel
private theorem test_4_16 : segment pairFew 4 16 = true := by decide +kernel
private theorem test_4_17 : segment pairFew 4 17 = true := by decide +kernel
private theorem test_4_18 : segment pairFew 4 18 = true := by decide +kernel
private theorem test_4_19 : segment pairFew 4 19 = true := by decide +kernel
private theorem test_4_20 : segment pairFew 4 20 = true := by decide +kernel
private theorem test_4_21 : segment pairFew 4 21 = true := by decide +kernel
private theorem test_5_5 : segment pairFew 5 5 = true := by decide +kernel
private theorem test_5_6 : segment pairFew 5 6 = true := by decide +kernel
private theorem test_5_7 : segment pairFew 5 7 = true := by decide +kernel
private theorem test_5_8 : segment pairFew 5 8 = true := by decide +kernel
private theorem test_5_9 : segment pairFew 5 9 = true := by decide +kernel
private theorem test_5_10 : segment pairFew 5 10 = true := by decide +kernel
private theorem test_5_11 : segment pairFew 5 11 = true := by decide +kernel
private theorem test_5_12 : segment pairFew 5 12 = true := by decide +kernel
private theorem test_5_13 : segment pairFew 5 13 = true := by decide +kernel
private theorem test_5_14 : segment pairFew 5 14 = true := by decide +kernel
private theorem test_5_15 : segment pairFew 5 15 = true := by decide +kernel
private theorem test_5_16 : segment pairFew 5 16 = true := by decide +kernel
private theorem test_5_17 : segment pairFew 5 17 = true := by decide +kernel
private theorem test_5_18 : segment pairFew 5 18 = true := by decide +kernel
private theorem test_5_19 : segment pairFew 5 19 = true := by decide +kernel
private theorem test_5_20 : segment pairFew 5 20 = true := by decide +kernel
private theorem test_5_21 : segment pairFew 5 21 = true := by decide +kernel

theorem pairFew_checked : checked pairFew = true :=
  checked_of_segments pairFew
    test_1_1 test_1_2 test_1_3 test_1_4 test_1_5 test_1_6
    test_1_7 test_1_8 test_1_9 test_1_10 test_1_11 test_1_12
    test_1_13 test_1_14 test_1_15 test_1_16 test_1_17 test_1_18
    test_1_19 test_1_20 test_1_21 test_2_2 test_2_3 test_2_4
    test_2_5 test_2_6 test_2_7 test_2_8 test_2_9 test_2_10
    test_2_11 test_2_12 test_2_13 test_2_14 test_2_15 test_2_16
    test_2_17 test_2_18 test_2_19 test_2_20 test_2_21 test_3_3
    test_3_4 test_3_5 test_3_6 test_3_7 test_3_8 test_3_9
    test_3_10 test_3_11 test_3_12 test_3_13 test_3_14 test_3_15
    test_3_16 test_3_17 test_3_18 test_3_19 test_3_20 test_3_21
    test_4_4 test_4_5 test_4_6 test_4_7 test_4_8 test_4_9
    test_4_10 test_4_11 test_4_12 test_4_13 test_4_14 test_4_15
    test_4_16 test_4_17 test_4_18 test_4_19 test_4_20 test_4_21
    test_5_5 test_5_6 test_5_7 test_5_8 test_5_9 test_5_10
    test_5_11 test_5_12 test_5_13 test_5_14 test_5_15 test_5_16
    test_5_17 test_5_18 test_5_19 test_5_20 test_5_21

end Wilf.Six
