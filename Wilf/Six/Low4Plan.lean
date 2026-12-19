module

public import Wilf.Six.Segments

@[expose] public section

namespace Wilf.Six

/-- All coefficients are integers. The check covers lengths up to 21,
    with both increments for the tail. -/
def low4 : Plan where
  kind := 4
  x := fun j =>
    if j = 1 then (81250) else
    if j = 2 then (62500) else
    if j = 3 then (57501) else
    if j = 4 then (57501) else
    if j = 5 then (53764) else
    if j = 6 then (53764) else
    if j = 7 then (51978) else
    if j = 8 then (48407) else
    if j = 9 then (28869) else 0
  mass := -14472795333
  letters := -25125459122
  axes := 10297213471
  shift := 15045506542
  rank := 9363866188
  step := 0
  L := fun s =>
    if s = 1 then (7492472542) else
    if s = 2 then (-2895546463) else
    if s = 3 then (-3934147458) else 0
  P := fun s =>
    if s = 1 then (100) else
    if s = 2 then (100) else
    if s = 3 then (100) else
    if s = 4 then (777053866) else
    if s = 5 then (100) else 0
  Z := fun s j =>
    if s = 1 then (if j = 1 then (7552929183) else
    if j = 2 then (100) else
    if j = 3 then (100) else 0) else
    if s = 2 then (if j = 1 then (100) else
    if j = 2 then (100) else
    if j = 3 then (100) else 0) else
    if s = 3 then (if j = 1 then (595404876) else
    if j = 2 then (100) else
    if j = 3 then (100) else 0) else
    if s = 4 then (if j = 1 then (4037751604) else
    if j = 2 then (3556627356) else
    if j = 3 then (2113254611) else 0) else
    if s = 5 then (if j = 1 then (100) else
    if j = 2 then (100) else
    if j = 3 then (100) else 0) else 0
  E := fun s q =>
    if s = 1 then (if q = 1 then (⟨-19376410434, 0, 0, 0⟩) else
      if q = 2 then (⟨-12601299993, 4894141834, 2658787249, 0⟩) else
      if q = 3 then (⟨725438614, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else
    if s = 2 then (if q = 1 then (⟨5276193198, 0, 0, 0⟩) else
      if q = 2 then (⟨-29667685335, 0, 0, 0⟩) else
      if q = 3 then (⟨-21888290989, 0, 0, 0⟩) else
      if q = 5 then (⟨-2537182092, 0, 0, 0⟩) else
      if q = 7 then (⟨-268571045, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else
    if s = 3 then (if q = 2 then (⟨-1145932276, 0, 0, 0⟩) else
      if q = 3 then (⟨-62401957891, 711089680, 0, 0⟩) else
      if q = 4 then (⟨-11441613488, 0, 0, 0⟩) else
      if q = 7 then (⟨-6992171425, 0, 0, 0⟩) else
      if q = 8 then (⟨-5225021997, 0, 0, 0⟩) else
      if q = 9 then (⟨-1473825655, 735326286, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else
    if s = 4 then (if q = 3 then (⟨-5374479759, 4195995323, 0, 0⟩) else
      if q = 4 then (⟨-2487734271, 0, 0, 0⟩) else
      if q = 5 then (⟨-7764477757, 0, 0, 0⟩) else
      if q = 6 then (⟨-5067552186, 0, 0, 0⟩) else
      if q = 7 then (⟨-5238707266, 0, 0, 0⟩) else
      if q = 8 then (⟨-3388248732, 0, 0, 0⟩) else
      if q = 9 then (⟨838834151, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  U := fun s q =>
    if s = 2 then (if q = 2 then (⟨26523052772, 0, 0, 0⟩) else
      if q = 3 then (⟨17446044787, 0, 0, 0⟩) else
      if q = 4 then (⟨3072806795, 1565235198, 0, 0⟩) else
      if q = 5 then (⟨2537182092, 0, 0, 0⟩) else
      if q = 6 then (⟨0, 940778025, 0, 0⟩) else
      if q = 7 then (⟨268571045, 0, 0, 0⟩) else
      if q = 8 then (⟨494506977, 0, 0, 0⟩) else
      if q = 9 then (⟨228878807, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else
    if s = 3 then (if q = 3 then (⟨45460837880, 1391316453, 0, 0⟩) else
      if q = 4 then (⟨4764030380, 2568140252, 0, 0⟩) else
      if q = 5 then (⟨-414297284, 803632733, 0, 0⟩) else
      if q = 6 then (⟨280711182, 53004918, 0, 0⟩) else
      if q = 7 then (⟨2823386045, 0, 0, 0⟩) else
      if q = 8 then (⟨1920626675, 0, 0, 0⟩) else
      if q = 9 then (⟨382607219, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else
    if s = 4 then (if q = 4 then (⟨0, 481124248, 721686372, 0⟩) else
      if q = 5 then (⟨3874535514, 775144622, 0, 0⟩) else
      if q = 6 then (⟨2266672922, 288674549, 0, 0⟩) else
      if q = 7 then (⟨2297736220, 30222251, 0, 0⟩) else
      if q = 8 then (⟨1172834961, 160374749, 0, 0⟩) else
      if q = 9 then (⟨-413239037, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  bonus := fun s h r =>
    if r ≤ 1 ∧ 4-s ≤ h then (if s = 1 then (32657241294) else
    if s = 2 then (60370162916) else
    if s = 3 then (78837565106) else 0) else 0
  target := 808200203096

set_option maxHeartbeats 80000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem low4_margin : low4.Margin 56 := by decide +kernel

private theorem test_1_1 : segment low4 1 1 = true := by decide +kernel
private theorem test_1_2 : segment low4 1 2 = true := by decide +kernel
private theorem test_1_3 : segment low4 1 3 = true := by decide +kernel
private theorem test_1_4 : segment low4 1 4 = true := by decide +kernel
private theorem test_1_5 : segment low4 1 5 = true := by decide +kernel
private theorem test_1_6 : segment low4 1 6 = true := by decide +kernel
private theorem test_1_7 : segment low4 1 7 = true := by decide +kernel
private theorem test_1_8 : segment low4 1 8 = true := by decide +kernel
private theorem test_1_9 : segment low4 1 9 = true := by decide +kernel
private theorem test_1_10 : segment low4 1 10 = true := by decide +kernel
private theorem test_1_11 : segment low4 1 11 = true := by decide +kernel
private theorem test_1_12 : segment low4 1 12 = true := by decide +kernel
private theorem test_1_13 : segment low4 1 13 = true := by decide +kernel
private theorem test_1_14 : segment low4 1 14 = true := by decide +kernel
private theorem test_1_15 : segment low4 1 15 = true := by decide +kernel
private theorem test_1_16 : segment low4 1 16 = true := by decide +kernel
private theorem test_1_17 : segment low4 1 17 = true := by decide +kernel
private theorem test_1_18 : segment low4 1 18 = true := by decide +kernel
private theorem test_1_19 : segment low4 1 19 = true := by decide +kernel
private theorem test_1_20 : segment low4 1 20 = true := by decide +kernel
private theorem test_1_21 : segment low4 1 21 = true := by decide +kernel
private theorem test_2_2 : segment low4 2 2 = true := by decide +kernel
private theorem test_2_3 : segment low4 2 3 = true := by decide +kernel
private theorem test_2_4 : segment low4 2 4 = true := by decide +kernel
private theorem test_2_5 : segment low4 2 5 = true := by decide +kernel
private theorem test_2_6 : segment low4 2 6 = true := by decide +kernel
private theorem test_2_7 : segment low4 2 7 = true := by decide +kernel
private theorem test_2_8 : segment low4 2 8 = true := by decide +kernel
private theorem test_2_9 : segment low4 2 9 = true := by decide +kernel
private theorem test_2_10 : segment low4 2 10 = true := by decide +kernel
private theorem test_2_11 : segment low4 2 11 = true := by decide +kernel
private theorem test_2_12 : segment low4 2 12 = true := by decide +kernel
private theorem test_2_13 : segment low4 2 13 = true := by decide +kernel
private theorem test_2_14 : segment low4 2 14 = true := by decide +kernel
private theorem test_2_15 : segment low4 2 15 = true := by decide +kernel
private theorem test_2_16 : segment low4 2 16 = true := by decide +kernel
private theorem test_2_17 : segment low4 2 17 = true := by decide +kernel
private theorem test_2_18 : segment low4 2 18 = true := by decide +kernel
private theorem test_2_19 : segment low4 2 19 = true := by decide +kernel
private theorem test_2_20 : segment low4 2 20 = true := by decide +kernel
private theorem test_2_21 : segment low4 2 21 = true := by decide +kernel
private theorem test_3_3 : segment low4 3 3 = true := by decide +kernel
private theorem test_3_4 : segment low4 3 4 = true := by decide +kernel
private theorem test_3_5 : segment low4 3 5 = true := by decide +kernel
private theorem test_3_6 : segment low4 3 6 = true := by decide +kernel
private theorem test_3_7 : segment low4 3 7 = true := by decide +kernel
private theorem test_3_8 : segment low4 3 8 = true := by decide +kernel
private theorem test_3_9 : segment low4 3 9 = true := by decide +kernel
private theorem test_3_10 : segment low4 3 10 = true := by decide +kernel
private theorem test_3_11 : segment low4 3 11 = true := by decide +kernel
private theorem test_3_12 : segment low4 3 12 = true := by decide +kernel
private theorem test_3_13 : segment low4 3 13 = true := by decide +kernel
private theorem test_3_14 : segment low4 3 14 = true := by decide +kernel
private theorem test_3_15 : segment low4 3 15 = true := by decide +kernel
private theorem test_3_16 : segment low4 3 16 = true := by decide +kernel
private theorem test_3_17 : segment low4 3 17 = true := by decide +kernel
private theorem test_3_18 : segment low4 3 18 = true := by decide +kernel
private theorem test_3_19 : segment low4 3 19 = true := by decide +kernel
private theorem test_3_20 : segment low4 3 20 = true := by decide +kernel
private theorem test_3_21 : segment low4 3 21 = true := by decide +kernel
private theorem test_4_4 : segment low4 4 4 = true := by decide +kernel
private theorem test_4_5 : segment low4 4 5 = true := by decide +kernel
private theorem test_4_6 : segment low4 4 6 = true := by decide +kernel
private theorem test_4_7 : segment low4 4 7 = true := by decide +kernel
private theorem test_4_8 : segment low4 4 8 = true := by decide +kernel
private theorem test_4_9 : segment low4 4 9 = true := by decide +kernel
private theorem test_4_10 : segment low4 4 10 = true := by decide +kernel
private theorem test_4_11 : segment low4 4 11 = true := by decide +kernel
private theorem test_4_12 : segment low4 4 12 = true := by decide +kernel
private theorem test_4_13 : segment low4 4 13 = true := by decide +kernel
private theorem test_4_14 : segment low4 4 14 = true := by decide +kernel
private theorem test_4_15 : segment low4 4 15 = true := by decide +kernel
private theorem test_4_16 : segment low4 4 16 = true := by decide +kernel
private theorem test_4_17 : segment low4 4 17 = true := by decide +kernel
private theorem test_4_18 : segment low4 4 18 = true := by decide +kernel
private theorem test_4_19 : segment low4 4 19 = true := by decide +kernel
private theorem test_4_20 : segment low4 4 20 = true := by decide +kernel
private theorem test_4_21 : segment low4 4 21 = true := by decide +kernel
private theorem test_5_5 : segment low4 5 5 = true := by decide +kernel
private theorem test_5_6 : segment low4 5 6 = true := by decide +kernel
private theorem test_5_7 : segment low4 5 7 = true := by decide +kernel
private theorem test_5_8 : segment low4 5 8 = true := by decide +kernel
private theorem test_5_9 : segment low4 5 9 = true := by decide +kernel
private theorem test_5_10 : segment low4 5 10 = true := by decide +kernel
private theorem test_5_11 : segment low4 5 11 = true := by decide +kernel
private theorem test_5_12 : segment low4 5 12 = true := by decide +kernel
private theorem test_5_13 : segment low4 5 13 = true := by decide +kernel
private theorem test_5_14 : segment low4 5 14 = true := by decide +kernel
private theorem test_5_15 : segment low4 5 15 = true := by decide +kernel
private theorem test_5_16 : segment low4 5 16 = true := by decide +kernel
private theorem test_5_17 : segment low4 5 17 = true := by decide +kernel
private theorem test_5_18 : segment low4 5 18 = true := by decide +kernel
private theorem test_5_19 : segment low4 5 19 = true := by decide +kernel
private theorem test_5_20 : segment low4 5 20 = true := by decide +kernel
private theorem test_5_21 : segment low4 5 21 = true := by decide +kernel

theorem low4_checked : checked low4 = true :=
  checked_of_segments low4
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
