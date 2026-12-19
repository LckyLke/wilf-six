module

public import Wilf.Six.Segments

@[expose] public section

namespace Wilf.Six

/-- All coefficients are integers. The check covers lengths up to 21,
    with both increments for the tail. -/
def support5 : Plan where
  kind := 5
  x := fun j =>
    if j = 1 then (75000) else
    if j = 2 then (50000) else
    if j = 3 then (37500) else
    if j = 4 then (37500) else
    if j = 5 then (37500) else
    if j = 6 then (37500) else
    if j = 7 then (37500) else
    if j = 8 then (25000) else
    if j = 9 then (26074) else
    if j = 10 then (25000) else
    if j = 11 then (12500) else 0
  mass := 195431771
  letters := -198991104097
  axes := -126592670993
  shift := 22117955222
  rank := 22783309971
  step := 21496119016
  L := fun s =>
    if s = 1 then (22455763458) else
    if s = 2 then (7660518952) else
    if s = 3 then (11254295516) else
    if s = 4 then (-20771999136) else 0
  P := fun s =>
    if s = 1 then (100) else
    if s = 2 then (100) else
    if s = 3 then (1370623229) else
    if s = 4 then (100) else
    if s = 5 then (4484789138) else 0
  Z := fun s j =>
    if s = 1 then (if j = 1 then (9233604110) else
    if j = 2 then (1594715177) else
    if j = 3 then (100) else 0) else
    if s = 2 then (if j = 1 then (8889870389) else
    if j = 2 then (100) else
    if j = 3 then (100) else 0) else
    if s = 3 then (if j = 1 then (1166975716) else
    if j = 2 then (100) else
    if j = 3 then (100) else 0) else
    if s = 4 then (if j = 1 then (1496119116) else
    if j = 2 then (561750854) else
    if j = 3 then (100) else 0) else
    if s = 5 then (if j = 1 then (1223749226) else
    if j = 2 then (100) else
    if j = 3 then (100) else 0) else 0
  E := fun s q =>
    if s = 1 then (if q = 1 then (⟨-91684397404, 16573865343, 0, 0⟩) else
      if q = 2 then (⟨-61859474853, 67327524068, 51071816547, 12426444820⟩) else
      if q = 3 then (⟨-20220772415, 66523430349, 27878486145, 0⟩) else
      if q = 4 then (⟨45317294559, 33863849519, 0, 0⟩) else
      if q = 5 then (⟨60967185905, 0, 16205039259, 4508918914⟩) else
      if q = 6 then (⟨29463415897, 0, 36505081133, 15712647048⟩) else
      if q = 7 then (⟨0, 21438143529, 40075926579, 15787245725⟩) else
      if q = 8 then (⟨0, 17039566395, 33241510261, 8421391751⟩) else
      if q = 9 then (⟨11597047467, 2896794792, 21079270997, 5522129884⟩) else
      if q = 10 then (⟨0, 0, 22689692869, 11320653618⟩) else
      if q = 11 then (⟨0, 0, 24549892711, 0⟩) else
      if q = 12 then (⟨0, 0, 3880401532, 0⟩) else
      if q = 13 then (⟨0, 0, 13716583639, 0⟩) else
      if q = 14 then (⟨0, 0, 7122284878, 0⟩) else
      if q = 15 then (⟨0, 0, 6378860310, 0⟩) else
      if q = 16 then (⟨0, 0, 4784145232, 0⟩) else
      if q = 17 then (⟨-1594715077, 0, 5154609557, 0⟩) else ⟨0, 0, 0, 0⟩) else
    if s = 2 then (if q = 1 then (⟨-32204652326, 0, 0, 0⟩) else
      if q = 2 then (⟨0, 10348023891, 0, 0⟩) else
      if q = 3 then (⟨-27788298200, 0, 0, 0⟩) else
      if q = 4 then (⟨-32294145828, 0, 0, 0⟩) else
      if q = 5 then (⟨-10370248630, 0, 0, 0⟩) else
      if q = 6 then (⟨6610996244, 0, 5868749104, 0⟩) else
      if q = 7 then (⟨5632981047, 0, 0, 0⟩) else
      if q = 8 then (⟨-5310217615, 165266824, 0, 0⟩) else
      if q = 9 then (⟨-8643691139, 0, 0, 0⟩) else
      if q = 10 then (⟨-1551448213, 0, 0, 0⟩) else
      if q = 12 then (⟨0, 0, 4303356915, 0⟩) else
      if q = 13 then (⟨-2419837685, 0, 0, 0⟩) else
      if q = 14 then (⟨0, 0, 491129140, 0⟩) else ⟨0, 0, 0, 0⟩) else
    if s = 3 then (if q = 2 then (⟨-11548267852, 0, 0, 0⟩) else
      if q = 3 then (⟨-77847279815, 0, 0, 0⟩) else
      if q = 4 then (⟨-21783508441, 0, 0, 0⟩) else
      if q = 5 then (⟨-14872835089, 0, 0, 0⟩) else
      if q = 6 then (⟨-12177973348, 0, 0, 0⟩) else
      if q = 7 then (⟨-12294642221, 0, 0, 0⟩) else
      if q = 8 then (⟨-18540435321, 1447942601, 0, 0⟩) else
      if q = 9 then (⟨-14037378098, 0, 0, 0⟩) else
      if q = 10 then (⟨-14472289997, 1554887277, 0, 0⟩) else
      if q = 11 then (⟨-12262168847, 0, 0, 0⟩) else
      if q = 12 then (⟨-13964719423, 0, 0, 0⟩) else
      if q = 13 then (⟨-10584404950, 0, 0, 0⟩) else
      if q = 14 then (⟨-7857887647, 0, 0, 0⟩) else
      if q = 15 then (⟨-703958448, 0, 0, 0⟩) else
      if q = 17 then (⟨4314668177, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else
    if s = 4 then (if q = 3 then (⟨-1848586213, 0, 0, 0⟩) else
      if q = 4 then (⟨-47494051023, 0, 0, 0⟩) else
      if q = 5 then (⟨-8243222195, 0, 0, 0⟩) else
      if q = 6 then (⟨-7174014992, 0, 0, 0⟩) else
      if q = 7 then (⟨-8542316699, 862560153, 0, 0⟩) else
      if q = 8 then (⟨-9728887640, 0, 0, 0⟩) else
      if q = 9 then (⟨-6095891988, 0, 0, 0⟩) else
      if q = 10 then (⟨-5746045943, 0, 0, 0⟩) else
      if q = 11 then (⟨-7633083573, 0, 0, 0⟩) else
      if q = 12 then (⟨-5076273197, 0, 0, 0⟩) else
      if q = 13 then (⟨-4246496588, 0, 0, 0⟩) else
      if q = 14 then (⟨-2315218088, 0, 0, 0⟩) else
      if q = 15 then (⟨-2422964484, 0, 0, 0⟩) else
      if q = 16 then (⟨-804779430, 0, 0, 0⟩) else
      if q = 17 then (⟨-627089386, 0, 0, 136014915⟩) else ⟨0, 0, 0, 0⟩) else
    if s = 5 then (if q = 4 then (⟨-13057409306, 0, 0, 0⟩) else
      if q = 5 then (⟨-9565014787, 0, 0, 0⟩) else
      if q = 6 then (⟨-9193817527, 0, 0, 0⟩) else
      if q = 7 then (⟨-8072620268, 0, 0, 0⟩) else
      if q = 8 then (⟨-10353335551, 0, 0, 0⟩) else
      if q = 9 then (⟨-3213369947, 0, 0, 0⟩) else
      if q = 10 then (⟨-7934155661, 0, 860033912, 0⟩) else
      if q = 11 then (⟨-3279231087, 567875398, 0, 0⟩) else
      if q = 12 then (⟨-621038926, 0, 0, 0⟩) else
      if q = 13 then (⟨-2083997071, 0, 0, 0⟩) else
      if q = 14 then (⟨-406666985, 0, 0, 0⟩) else
      if q = 15 then (⟨-1307165274, 0, 0, 0⟩) else
      if q = 16 then (⟨-1233237957, 0, 0, 0⟩) else
      if q = 17 then (⟨64865431, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  U := fun s q =>
    if s = 2 then (if q = 2 then (⟨-12834206290, 0, 0, 0⟩) else
      if q = 3 then (⟨12000646938, 18502162, 0, 0⟩) else
      if q = 4 then (⟨10531653432, 0, 1886004899, 0⟩) else
      if q = 5 then (⟨1079800142, 105420130, 2271529272, 0⟩) else
      if q = 6 then (⟨-4113029394, 0, 0, 547387866⟩) else
      if q = 7 then (⟨-3645102725, 0, 2236857463, 0⟩) else
      if q = 8 then (⟨-67758037, 0, 1211080435, 0⟩) else
      if q = 9 then (⟨366453620, 0, 1362284608, 0⟩) else
      if q = 10 then (⟨-927265573, 0, 1209347066, 0⟩) else
      if q = 11 then (⟨-1493117295, 0, 1257358058, 0⟩) else
      if q = 12 then (⟨-662054910, 0, 0, 0⟩) else
      if q = 13 then (⟨-151007384, 0, 496698482, 0⟩) else
      if q = 14 then (⟨-65483885, 0, 0, 0⟩) else
      if q = 15 then (⟨-23928226, 0, 23928226, 0⟩) else
      if q = 17 then (⟨-185232162, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else
    if s = 3 then (if q = 3 then (⟨51370623129, 0, 0, 0⟩) else
      if q = 4 then (⟨8025646845, 706713459, 0, 0⟩) else
      if q = 5 then (⟨3123221381, 1343512718, 0, 0⟩) else
      if q = 6 then (⟨1817917799, 1051573986, 0, 0⟩) else
      if q = 7 then (⟨2117987642, 607896389, 0, 0⟩) else
      if q = 8 then (⟨4174582986, 0, 0, 0⟩) else
      if q = 9 then (⟨2545852096, 431800517, 0, 0⟩) else
      if q = 10 then (⟨2507798105, 0, 0, 0⟩) else
      if q = 11 then (⟨2131166916, 134845137, 0, 0⟩) else
      if q = 12 then (⟨2430488151, 159544118, 0, 0⟩) else
      if q = 13 then (⟨1632000022, 146578492, 0, 0⟩) else
      if q = 14 then (⟨969592789, 236485239, 0, 0⟩) else
      if q = 15 then (⟨-278299833, 153300205, 0, 0⟩) else
      if q = 16 then (⟨-382851618, 221601838, 0, 0⟩) else
      if q = 17 then (⟨-1024484051, 0, 0, 229226958⟩) else ⟨0, 0, 0, 0⟩) else
    if s = 4 then (if q = 4 then (⟨36930197325, 586174523, 0, 0⟩) else
      if q = 5 then (⟨4328764818, 1098835760, 0, 0⟩) else
      if q = 6 then (⟨3201077488, 913453243, 0, 0⟩) else
      if q = 7 then (⟨3370415161, 0, 0, 482670005⟩) else
      if q = 8 then (⟨3489642497, 846047026, 0, 0⟩) else
      if q = 9 then (⟨1732138075, 716784235, 0, 0⟩) else
      if q = 10 then (⟨1707307650, 391768616, 0, 0⟩) else
      if q = 11 then (⟨2072944077, 480221710, 0, 0⟩) else
      if q = 12 then (⟨1068760491, 408786115, 92510928, 0⟩) else
      if q = 13 then (⟨798518742, 400520684, 21792109, 0⟩) else
      if q = 14 then (⟨288224645, 276496157, 59714364, 0⟩) else
      if q = 15 then (⟨349036159, 243852027, 19456382, 0⟩) else
      if q = 16 then (⟨39854530, 155720345, 0, 0⟩) else
      if q = 17 then (⟨26009937, 88987454, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else
    if s = 5 then (if q = 5 then (⟨-1746197259, 0, 0, 0⟩) else
      if q = 6 then (⟨-1121197259, 0, 0, 0⟩) else
      if q = 7 then (⟨-1121197259, 0, 0, 0⟩) else
      if q = 8 then (⟨187230641, 0, 0, 0⟩) else
      if q = 9 then (⟨-2429625160, 0, 0, 0⟩) else
      if q = 10 then (⟨-46154869, 0, 0, 0⟩) else
      if q = 11 then (⟨-1486395402, 0, 0, 0⟩) else
      if q = 12 then (⟨-1831041507, 0, 0, 0⟩) else
      if q = 13 then (⟨-916041604, 0, 0, 0⟩) else
      if q = 14 then (⟨-1060388082, 0, 0, 0⟩) else
      if q = 15 then (⟨-570166489, 0, 0, 0⟩) else
      if q = 16 then (⟨-452014305, 0, 0, 0⟩) else
      if q = 17 then (⟨-644307279, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  bonus := fun s h r =>
    if r = 0 ∧ 5-s ≤ h then (if s = 2 then (14928388835) else
    if s = 3 then (107868888331) else
    if s = 4 then (44576312616) else 0) else 0
  target := 1450854334740

set_option maxHeartbeats 80000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem support5_margin : support5.Margin 16 := by decide +kernel

private theorem test_1_1 : segment support5 1 1 = true := by decide +kernel
private theorem test_1_2 : segment support5 1 2 = true := by decide +kernel
private theorem test_1_3 : segment support5 1 3 = true := by decide +kernel
private theorem test_1_4 : segment support5 1 4 = true := by decide +kernel
private theorem test_1_5 : segment support5 1 5 = true := by decide +kernel
private theorem test_1_6 : segment support5 1 6 = true := by decide +kernel
private theorem test_1_7 : segment support5 1 7 = true := by decide +kernel
private theorem test_1_8 : segment support5 1 8 = true := by decide +kernel
private theorem test_1_9 : segment support5 1 9 = true := by decide +kernel
private theorem test_1_10 : segment support5 1 10 = true := by decide +kernel
private theorem test_1_11 : segment support5 1 11 = true := by decide +kernel
private theorem test_1_12 : segment support5 1 12 = true := by decide +kernel
private theorem test_1_13 : segment support5 1 13 = true := by decide +kernel
private theorem test_1_14 : segment support5 1 14 = true := by decide +kernel
private theorem test_1_15 : segment support5 1 15 = true := by decide +kernel
private theorem test_1_16 : segment support5 1 16 = true := by decide +kernel
private theorem test_1_17 : segment support5 1 17 = true := by decide +kernel
private theorem test_1_18 : segment support5 1 18 = true := by decide +kernel
private theorem test_1_19 : segment support5 1 19 = true := by decide +kernel
private theorem test_1_20 : segment support5 1 20 = true := by decide +kernel
private theorem test_1_21 : segment support5 1 21 = true := by decide +kernel
private theorem test_2_2 : segment support5 2 2 = true := by decide +kernel
private theorem test_2_3 : segment support5 2 3 = true := by decide +kernel
private theorem test_2_4 : segment support5 2 4 = true := by decide +kernel
private theorem test_2_5 : segment support5 2 5 = true := by decide +kernel
private theorem test_2_6 : segment support5 2 6 = true := by decide +kernel
private theorem test_2_7 : segment support5 2 7 = true := by decide +kernel
private theorem test_2_8 : segment support5 2 8 = true := by decide +kernel
private theorem test_2_9 : segment support5 2 9 = true := by decide +kernel
private theorem test_2_10 : segment support5 2 10 = true := by decide +kernel
private theorem test_2_11 : segment support5 2 11 = true := by decide +kernel
private theorem test_2_12 : segment support5 2 12 = true := by decide +kernel
private theorem test_2_13 : segment support5 2 13 = true := by decide +kernel
private theorem test_2_14 : segment support5 2 14 = true := by decide +kernel
private theorem test_2_15 : segment support5 2 15 = true := by decide +kernel
private theorem test_2_16 : segment support5 2 16 = true := by decide +kernel
private theorem test_2_17 : segment support5 2 17 = true := by decide +kernel
private theorem test_2_18 : segment support5 2 18 = true := by decide +kernel
private theorem test_2_19 : segment support5 2 19 = true := by decide +kernel
private theorem test_2_20 : segment support5 2 20 = true := by decide +kernel
private theorem test_2_21 : segment support5 2 21 = true := by decide +kernel
private theorem test_3_3 : segment support5 3 3 = true := by decide +kernel
private theorem test_3_4 : segment support5 3 4 = true := by decide +kernel
private theorem test_3_5 : segment support5 3 5 = true := by decide +kernel
private theorem test_3_6 : segment support5 3 6 = true := by decide +kernel
private theorem test_3_7 : segment support5 3 7 = true := by decide +kernel
private theorem test_3_8 : segment support5 3 8 = true := by decide +kernel
private theorem test_3_9 : segment support5 3 9 = true := by decide +kernel
private theorem test_3_10 : segment support5 3 10 = true := by decide +kernel
private theorem test_3_11 : segment support5 3 11 = true := by decide +kernel
private theorem test_3_12 : segment support5 3 12 = true := by decide +kernel
private theorem test_3_13 : segment support5 3 13 = true := by decide +kernel
private theorem test_3_14 : segment support5 3 14 = true := by decide +kernel
private theorem test_3_15 : segment support5 3 15 = true := by decide +kernel
private theorem test_3_16 : segment support5 3 16 = true := by decide +kernel
private theorem test_3_17 : segment support5 3 17 = true := by decide +kernel
private theorem test_3_18 : segment support5 3 18 = true := by decide +kernel
private theorem test_3_19 : segment support5 3 19 = true := by decide +kernel
private theorem test_3_20 : segment support5 3 20 = true := by decide +kernel
private theorem test_3_21 : segment support5 3 21 = true := by decide +kernel
private theorem test_4_4 : segment support5 4 4 = true := by decide +kernel
private theorem test_4_5 : segment support5 4 5 = true := by decide +kernel
private theorem test_4_6 : segment support5 4 6 = true := by decide +kernel
private theorem test_4_7 : segment support5 4 7 = true := by decide +kernel
private theorem test_4_8 : segment support5 4 8 = true := by decide +kernel
private theorem test_4_9 : segment support5 4 9 = true := by decide +kernel
private theorem test_4_10 : segment support5 4 10 = true := by decide +kernel
private theorem test_4_11 : segment support5 4 11 = true := by decide +kernel
private theorem test_4_12 : segment support5 4 12 = true := by decide +kernel
private theorem test_4_13 : segment support5 4 13 = true := by decide +kernel
private theorem test_4_14 : segment support5 4 14 = true := by decide +kernel
private theorem test_4_15 : segment support5 4 15 = true := by decide +kernel
private theorem test_4_16 : segment support5 4 16 = true := by decide +kernel
private theorem test_4_17 : segment support5 4 17 = true := by decide +kernel
private theorem test_4_18 : segment support5 4 18 = true := by decide +kernel
private theorem test_4_19 : segment support5 4 19 = true := by decide +kernel
private theorem test_4_20 : segment support5 4 20 = true := by decide +kernel
private theorem test_4_21 : segment support5 4 21 = true := by decide +kernel
private theorem test_5_5 : segment support5 5 5 = true := by decide +kernel
private theorem test_5_6 : segment support5 5 6 = true := by decide +kernel
private theorem test_5_7 : segment support5 5 7 = true := by decide +kernel
private theorem test_5_8 : segment support5 5 8 = true := by decide +kernel
private theorem test_5_9 : segment support5 5 9 = true := by decide +kernel
private theorem test_5_10 : segment support5 5 10 = true := by decide +kernel
private theorem test_5_11 : segment support5 5 11 = true := by decide +kernel
private theorem test_5_12 : segment support5 5 12 = true := by decide +kernel
private theorem test_5_13 : segment support5 5 13 = true := by decide +kernel
private theorem test_5_14 : segment support5 5 14 = true := by decide +kernel
private theorem test_5_15 : segment support5 5 15 = true := by decide +kernel
private theorem test_5_16 : segment support5 5 16 = true := by decide +kernel
private theorem test_5_17 : segment support5 5 17 = true := by decide +kernel
private theorem test_5_18 : segment support5 5 18 = true := by decide +kernel
private theorem test_5_19 : segment support5 5 19 = true := by decide +kernel
private theorem test_5_20 : segment support5 5 20 = true := by decide +kernel
private theorem test_5_21 : segment support5 5 21 = true := by decide +kernel

theorem support5_checked : checked support5 = true :=
  checked_of_segments support5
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
