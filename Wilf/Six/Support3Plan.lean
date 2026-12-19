module

public import Wilf.Six.Segments

@[expose] public section

namespace Wilf.Six

/-- All coefficients are integers. The check covers lengths up to 21,
    with both increments for the tail. -/
def support3 : Plan where
  kind := 3
  x := fun j =>
    if j = 1 then (79048) else
    if j = 2 then (70985) else
    if j = 3 then (45080) else
    if j = 4 then (45080) else
    if j = 5 then (45080) else
    if j = 6 then (45080) else
    if j = 7 then (45080) else
    if j = 8 then (45080) else
    if j = 9 then (41660) else
    if j = 10 then (29069) else
    if j = 11 then (7913) else
    if j = 12 then (140) else
    if j = 13 then (140) else
    if j = 14 then (140) else 0
  mass := 5553278158
  letters := -149659482166
  axes := -49087894211
  shift := 16190590970
  rank := 13555592423
  step := 0
  L := fun s =>
    if s = 1 then (7533586737) else
    if s = 2 then (-117793997) else 0
  P := fun s =>
    if s = 1 then (100) else
    if s = 2 then (100) else
    if s = 3 then (2570092677) else
    if s = 4 then (100) else
    if s = 5 then (100) else 0
  Z := fun s j =>
    if s = 1 then (if j = 1 then (6690829504) else
    if j = 2 then (562041028) else
    if j = 3 then (100) else 0) else
    if s = 2 then (if j = 1 then (5737628981) else
    if j = 2 then (100) else
    if j = 3 then (100) else 0) else
    if s = 3 then (if j = 1 then (12746032155) else
    if j = 2 then (11065382188) else
    if j = 3 then (7663455319) else 0) else
    if s = 4 then (if j = 1 then (100) else
    if j = 2 then (100) else
    if j = 3 then (100) else 0) else
    if s = 5 then (if j = 1 then (100) else
    if j = 2 then (100) else
    if j = 3 then (100) else 0) else 0
  E := fun s q =>
    if s = 1 then (if q = 1 then (⟨-88484591645, 0, 9949005246, 0⟩) else
      if q = 2 then (⟨-42998526239, 16131017266, 0, 0⟩) else
      if q = 3 then (⟨0, 2949675102, 59843864, 0⟩) else
      if q = 4 then (⟨29475277804, 0, 2878615045, 0⟩) else
      if q = 5 then (⟨21605913084, 9092586371, 3238033441, 0⟩) else
      if q = 6 then (⟨0, 5586651868, 9622234147, 0⟩) else
      if q = 7 then (⟨-562040928, 0, 5542513358, 0⟩) else ⟨0, 0, 0, 0⟩) else
    if s = 2 then (if q = 1 then (⟨-17772799249, 0, 0, 0⟩) else
      if q = 2 then (⟨-22327264339, 0, 0, 0⟩) else
      if q = 3 then (⟨-22717098524, 0, 0, 0⟩) else
      if q = 4 then (⟨-15639598654, 0, 0, 0⟩) else
      if q = 5 then (⟨825789665, 0, 2635004791, 0⟩) else
      if q = 6 then (⟨4756266927, 0, 0, 1634198921⟩) else
      if q = 7 then (⟨-1709274264, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else
    if s = 3 then (if q = 2 then (⟨-10411073295, 0, 0, 0⟩) else
      if q = 3 then (⟨-16559213238, 0, 0, 0⟩) else
      if q = 4 then (⟨-7686948989, 0, 0, 0⟩) else
      if q = 5 then (⟨1529288105, 0, 0, 0⟩) else
      if q = 6 then (⟨-1732103461, 0, 0, 0⟩) else
      if q = 7 then (⟨158132356, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  U := fun s q =>
    if s = 2 then (if q = 2 then (⟨8476671369, 1137283383, 0, 0⟩) else
      if q = 3 then (⟨9488390346, 0, 0, 0⟩) else
      if q = 4 then (⟨5791702584, 130771300, 0, 0⟩) else
      if q = 5 then (⟨-1167629459, 0, 0, 0⟩) else
      if q = 6 then (⟨-1833865275, 0, 0, 0⟩) else
      if q = 7 then (⟨-629292122, 0, 1053102862, 0⟩) else ⟨0, 0, 0, 0⟩) else
    if s = 3 then (if q = 3 then (⟨7336635291, 0, 0, 0⟩) else
      if q = 4 then (⟨1891242838, 11607695, 319879220, 0⟩) else
      if q = 5 then (⟨-2274062136, 0, 0, 210340488⟩) else
      if q = 7 then (⟨-384069032, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  bonus := fun _ _ _ => 0
  target := 0

set_option maxHeartbeats 80000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem support3_margin : support3.Margin 164 := by decide +kernel

private theorem test_1_1 : segment support3 1 1 = true := by decide +kernel
private theorem test_1_2 : segment support3 1 2 = true := by decide +kernel
private theorem test_1_3 : segment support3 1 3 = true := by decide +kernel
private theorem test_1_4 : segment support3 1 4 = true := by decide +kernel
private theorem test_1_5 : segment support3 1 5 = true := by decide +kernel
private theorem test_1_6 : segment support3 1 6 = true := by decide +kernel
private theorem test_1_7 : segment support3 1 7 = true := by decide +kernel
private theorem test_1_8 : segment support3 1 8 = true := by decide +kernel
private theorem test_1_9 : segment support3 1 9 = true := by decide +kernel
private theorem test_1_10 : segment support3 1 10 = true := by decide +kernel
private theorem test_1_11 : segment support3 1 11 = true := by decide +kernel
private theorem test_1_12 : segment support3 1 12 = true := by decide +kernel
private theorem test_1_13 : segment support3 1 13 = true := by decide +kernel
private theorem test_1_14 : segment support3 1 14 = true := by decide +kernel
private theorem test_1_15 : segment support3 1 15 = true := by decide +kernel
private theorem test_1_16 : segment support3 1 16 = true := by decide +kernel
private theorem test_1_17 : segment support3 1 17 = true := by decide +kernel
private theorem test_1_18 : segment support3 1 18 = true := by decide +kernel
private theorem test_1_19 : segment support3 1 19 = true := by decide +kernel
private theorem test_1_20 : segment support3 1 20 = true := by decide +kernel
private theorem test_1_21 : segment support3 1 21 = true := by decide +kernel
private theorem test_2_2 : segment support3 2 2 = true := by decide +kernel
private theorem test_2_3 : segment support3 2 3 = true := by decide +kernel
private theorem test_2_4 : segment support3 2 4 = true := by decide +kernel
private theorem test_2_5 : segment support3 2 5 = true := by decide +kernel
private theorem test_2_6 : segment support3 2 6 = true := by decide +kernel
private theorem test_2_7 : segment support3 2 7 = true := by decide +kernel
private theorem test_2_8 : segment support3 2 8 = true := by decide +kernel
private theorem test_2_9 : segment support3 2 9 = true := by decide +kernel
private theorem test_2_10 : segment support3 2 10 = true := by decide +kernel
private theorem test_2_11 : segment support3 2 11 = true := by decide +kernel
private theorem test_2_12 : segment support3 2 12 = true := by decide +kernel
private theorem test_2_13 : segment support3 2 13 = true := by decide +kernel
private theorem test_2_14 : segment support3 2 14 = true := by decide +kernel
private theorem test_2_15 : segment support3 2 15 = true := by decide +kernel
private theorem test_2_16 : segment support3 2 16 = true := by decide +kernel
private theorem test_2_17 : segment support3 2 17 = true := by decide +kernel
private theorem test_2_18 : segment support3 2 18 = true := by decide +kernel
private theorem test_2_19 : segment support3 2 19 = true := by decide +kernel
private theorem test_2_20 : segment support3 2 20 = true := by decide +kernel
private theorem test_2_21 : segment support3 2 21 = true := by decide +kernel
private theorem test_3_3 : segment support3 3 3 = true := by decide +kernel
private theorem test_3_4 : segment support3 3 4 = true := by decide +kernel
private theorem test_3_5 : segment support3 3 5 = true := by decide +kernel
private theorem test_3_6 : segment support3 3 6 = true := by decide +kernel
private theorem test_3_7 : segment support3 3 7 = true := by decide +kernel
private theorem test_3_8 : segment support3 3 8 = true := by decide +kernel
private theorem test_3_9 : segment support3 3 9 = true := by decide +kernel
private theorem test_3_10 : segment support3 3 10 = true := by decide +kernel
private theorem test_3_11 : segment support3 3 11 = true := by decide +kernel
private theorem test_3_12 : segment support3 3 12 = true := by decide +kernel
private theorem test_3_13 : segment support3 3 13 = true := by decide +kernel
private theorem test_3_14 : segment support3 3 14 = true := by decide +kernel
private theorem test_3_15 : segment support3 3 15 = true := by decide +kernel
private theorem test_3_16 : segment support3 3 16 = true := by decide +kernel
private theorem test_3_17 : segment support3 3 17 = true := by decide +kernel
private theorem test_3_18 : segment support3 3 18 = true := by decide +kernel
private theorem test_3_19 : segment support3 3 19 = true := by decide +kernel
private theorem test_3_20 : segment support3 3 20 = true := by decide +kernel
private theorem test_3_21 : segment support3 3 21 = true := by decide +kernel
private theorem test_4_4 : segment support3 4 4 = true := by decide +kernel
private theorem test_4_5 : segment support3 4 5 = true := by decide +kernel
private theorem test_4_6 : segment support3 4 6 = true := by decide +kernel
private theorem test_4_7 : segment support3 4 7 = true := by decide +kernel
private theorem test_4_8 : segment support3 4 8 = true := by decide +kernel
private theorem test_4_9 : segment support3 4 9 = true := by decide +kernel
private theorem test_4_10 : segment support3 4 10 = true := by decide +kernel
private theorem test_4_11 : segment support3 4 11 = true := by decide +kernel
private theorem test_4_12 : segment support3 4 12 = true := by decide +kernel
private theorem test_4_13 : segment support3 4 13 = true := by decide +kernel
private theorem test_4_14 : segment support3 4 14 = true := by decide +kernel
private theorem test_4_15 : segment support3 4 15 = true := by decide +kernel
private theorem test_4_16 : segment support3 4 16 = true := by decide +kernel
private theorem test_4_17 : segment support3 4 17 = true := by decide +kernel
private theorem test_4_18 : segment support3 4 18 = true := by decide +kernel
private theorem test_4_19 : segment support3 4 19 = true := by decide +kernel
private theorem test_4_20 : segment support3 4 20 = true := by decide +kernel
private theorem test_4_21 : segment support3 4 21 = true := by decide +kernel
private theorem test_5_5 : segment support3 5 5 = true := by decide +kernel
private theorem test_5_6 : segment support3 5 6 = true := by decide +kernel
private theorem test_5_7 : segment support3 5 7 = true := by decide +kernel
private theorem test_5_8 : segment support3 5 8 = true := by decide +kernel
private theorem test_5_9 : segment support3 5 9 = true := by decide +kernel
private theorem test_5_10 : segment support3 5 10 = true := by decide +kernel
private theorem test_5_11 : segment support3 5 11 = true := by decide +kernel
private theorem test_5_12 : segment support3 5 12 = true := by decide +kernel
private theorem test_5_13 : segment support3 5 13 = true := by decide +kernel
private theorem test_5_14 : segment support3 5 14 = true := by decide +kernel
private theorem test_5_15 : segment support3 5 15 = true := by decide +kernel
private theorem test_5_16 : segment support3 5 16 = true := by decide +kernel
private theorem test_5_17 : segment support3 5 17 = true := by decide +kernel
private theorem test_5_18 : segment support3 5 18 = true := by decide +kernel
private theorem test_5_19 : segment support3 5 19 = true := by decide +kernel
private theorem test_5_20 : segment support3 5 20 = true := by decide +kernel
private theorem test_5_21 : segment support3 5 21 = true := by decide +kernel

theorem support3_checked : checked support3 = true :=
  checked_of_segments support3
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
