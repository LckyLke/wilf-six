module

public import Wilf.Six.Segments

@[expose] public section

namespace Wilf.Six

/-- All coefficients are integers. The check covers lengths up to 21,
    with both increments for the tail. -/
def support4 : Plan where
  kind := 4
  x := fun j =>
    if j = 1 then (80498) else
    if j = 2 then (60455) else
    if j = 3 then (42984) else
    if j = 4 then (36993) else
    if j = 5 then (36993) else
    if j = 6 then (36993) else
    if j = 7 then (36993) else
    if j = 8 then (36993) else
    if j = 9 then (36449) else
    if j = 10 then (30925) else
    if j = 11 then (24125) else
    if j = 12 then (15606) else
    if j = 13 then (6250) else
    if j = 14 then (6164) else
    if j = 15 then (5397) else
    if j = 16 then (4148) else
    if j = 17 then (2590) else
    if j = 18 then (845) else
    if j = 19 then (196) else
    if j = 20 then (165) else
    if j = 21 then (163) else
    if j = 22 then (163) else
    if j = 23 then (163) else
    if j = 24 then (163) else
    if j = 25 then (163) else
    if j = 26 then (163) else 0
  mass := 5803904455
  letters := -324824336181
  axes := -64629236993
  shift := 23064549190
  rank := 24159785459
  step := 0
  L := fun s =>
    if s = 1 then (23452859859) else
    if s = 2 then (20423111146) else
    if s = 3 then (6377804238) else 0
  P := fun s =>
    if s = 1 then (100) else
    if s = 2 then (100) else
    if s = 3 then (100) else
    if s = 4 then (776432380) else
    if s = 5 then (100) else 0
  Z := fun s j =>
    if s = 1 then (if j = 1 then (6307908490) else
    if j = 2 then (2517937545) else
    if j = 3 then (100) else 0) else
    if s = 2 then (if j = 1 then (4733763973) else
    if j = 2 then (1530991400) else
    if j = 3 then (100) else 0) else
    if s = 3 then (if j = 1 then (2002494278) else
    if j = 2 then (100) else
    if j = 3 then (100) else 0) else
    if s = 4 then (if j = 1 then (2248127405) else
    if j = 2 then (2761931004) else
    if j = 3 then (1269884940) else 0) else
    if s = 5 then (if j = 1 then (100) else
    if j = 2 then (100) else
    if j = 3 then (100) else 0) else 0
  E := fun s q =>
    if s = 1 then (if q = 1 then (⟨-221152956153, 24455508360, 0, 0⟩) else
      if q = 2 then (⟨-125899071606, 0, 0, 0⟩) else
      if q = 3 then (⟨-76823121235, 14438412916, 12253449574, 0⟩) else
      if q = 4 then (⟨-37328838887, 24784903539, 11819145190, 2395417006⟩) else
      if q = 5 then (⟨-42422367066, 22412212844, 23918799306, 13542369638⟩) else
      if q = 6 then (⟨-63741152605, 29429345121, 36552138964, 18331907072⟩) else
      if q = 7 then (⟨-88233902855, 43846872130, 40151081806, 19887476128⟩) else
      if q = 8 then (⟨-65502961544, 45800008965, 29464767950, 6586252265⟩) else
      if q = 9 then (⟨-13702437234, 32139786384, 5697067408, 0⟩) else
      if q = 10 then (⟨10011304964, 5279420511, 4669904483, 5003484858⟩) else
      if q = 11 then (⟨-9928882982, 0, 17306172963, 17642608276⟩) else
      if q = 12 then (⟨-27585632779, 9308584175, 27245073095, 16683175042⟩) else
      if q = 13 then (⟨-15193491906, 15457513362, 16255479749, 9170952375⟩) else
      if q = 14 then (⟨25045560250, 0, 0, 0⟩) else
      if q = 16 then (⟨4852235693, 0, 0, 0⟩) else
      if q = 17 then (⟨-13533657468, 0, 0, 16865460883⟩) else
      if q = 18 then (⟨-6120522494, 0, 0, 15163786784⟩) else
      if q = 19 then (⟨1520432277, 0, 0, 10358748900⟩) else ⟨0, 0, 0, 0⟩) else
    if s = 2 then (if q = 1 then (⟨-30514318297, 0, 1277735047, 0⟩) else
      if q = 2 then (⟨-28409944427, 0, 0, 0⟩) else
      if q = 3 then (⟨-13088632007, 0, 0, 0⟩) else
      if q = 4 then (⟨-11226054747, 0, 0, 0⟩) else
      if q = 5 then (⟨2960723324, 0, 0, 0⟩) else
      if q = 6 then (⟨6217393293, 5603909224, 0, 0⟩) else
      if q = 7 then (⟨4181971632, 0, 0, 0⟩) else
      if q = 8 then (⟨-13004890022, 0, 0, 0⟩) else
      if q = 9 then (⟨-22298801861, 0, 0, 0⟩) else
      if q = 10 then (⟨-13561301707, 0, 35750645, 445689062⟩) else
      if q = 11 then (⟨-309578327, 0, 0, 0⟩) else
      if q = 12 then (⟨-936127108, 0, 0, 0⟩) else
      if q = 13 then (⟨-9640837952, 0, 0, 0⟩) else
      if q = 14 then (⟨-16676724170, 0, 0, 0⟩) else
      if q = 15 then (⟨-573753502, 0, 0, 0⟩) else
      if q = 16 then (⟨-537671449, 0, 0, 0⟩) else
      if q = 17 then (⟨-506099524, 0, 0, 0⟩) else
      if q = 18 then (⟨-7494141234, 0, 0, 0⟩) else
      if q = 19 then (⟨-7229679981, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else
    if s = 3 then (if q = 2 then (⟨-1402915914, 0, 0, 0⟩) else
      if q = 3 then (⟨-9278440728, 0, 0, 0⟩) else
      if q = 4 then (⟨-1144618249, 0, 0, 0⟩) else
      if q = 5 then (⟨-3296543348, 0, 0, 0⟩) else
      if q = 6 then (⟨-3834139243, 0, 0, 0⟩) else
      if q = 7 then (⟨-9178160386, 0, 0, 0⟩) else
      if q = 8 then (⟨-10147649616, 0, 0, 0⟩) else
      if q = 9 then (⟨-7190117264, 0, 0, 0⟩) else
      if q = 10 then (⟨-5521499594, 0, 0, 0⟩) else
      if q = 11 then (⟨-3323342787, 0, 0, 0⟩) else
      if q = 12 then (⟨-2442071182, 0, 0, 0⟩) else
      if q = 13 then (⟨-2750419256, 0, 0, 0⟩) else
      if q = 14 then (⟨-2856105512, 0, 0, 0⟩) else
      if q = 15 then (⟨-1857439565, 0, 0, 0⟩) else
      if q = 16 then (⟨-1832841832, 0, 0, 0⟩) else
      if q = 17 then (⟨23445379644, 0, 0, 0⟩) else
      if q = 19 then (⟨1620411504, 0, 3703236156, 0⟩) else ⟨0, 0, 0, 0⟩) else
    if s = 4 then (if q = 3 then (⟨-8169263566, 0, 0, 0⟩) else
      if q = 4 then (⟨-18061762794, 0, 0, 0⟩) else
      if q = 5 then (⟨-15103984590, 0, 0, 0⟩) else
      if q = 6 then (⟨-15023969426, 0, 0, 0⟩) else
      if q = 7 then (⟨-15337409777, 0, 0, 0⟩) else
      if q = 8 then (⟨-11830466514, 0, 0, 0⟩) else
      if q = 9 then (⟨-10535593087, 0, 0, 0⟩) else
      if q = 10 then (⟨-9069229353, 0, 0, 0⟩) else
      if q = 11 then (⟨-7732182732, 0, 0, 0⟩) else
      if q = 12 then (⟨-6489333507, 0, 0, 0⟩) else
      if q = 13 then (⟨-7494479883, 0, 0, 0⟩) else
      if q = 14 then (⟨-6600398120, 0, 0, 0⟩) else
      if q = 15 then (⟨-6758358309, 0, 0, 0⟩) else
      if q = 16 then (⟨-5256381562, 0, 0, 0⟩) else
      if q = 17 then (⟨6588805742, 0, 0, 613013386⟩) else
      if q = 18 then (⟨0, 0, 603509506, 0⟩) else
      if q = 19 then (⟨4173422478, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  U := fun s q =>
    if s = 1 then (if q = 11 then (⟨0, 38523887, 0, 0⟩) else
      if q = 14 then (⟨0, 45196605, 0, 0⟩) else
      if q = 15 then (⟨1452383053, 0, 139433645, 17937445⟩) else
      if q = 16 then (⟨0, 0, 0, 992085934⟩) else
      if q = 17 then (⟨0, 0, 781140240, 0⟩) else
      if q = 19 then (⟨0, 700348478, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else
    if s = 2 then (if q = 2 then (⟨0, 9364468429, 3091440473, 0⟩) else
      if q = 3 then (⟨-3776828876, 5836868402, 1663638604, 0⟩) else
      if q = 4 then (⟨-3243989130, 4895362405, 1819530576, 0⟩) else
      if q = 5 then (⟨-6283814569, 3969570088, 1281919615, 0⟩) else
      if q = 6 then (⟨-5484170198, 1572312374, 941303002, 0⟩) else
      if q = 7 then (⟨-2655257360, 1828766386, 277631575, 15706650⟩) else
      if q = 8 then (⟨2725681404, 756683917, 0, 0⟩) else
      if q = 9 then (⟨4752197494, 348652807, 0, 0⟩) else
      if q = 10 then (⟨3036392868, 0, 0, 0⟩) else
      if q = 11 then (⟨698152023, 0, 0, 0⟩) else
      if q = 12 then (⟨753841267, 0, 0, 0⟩) else
      if q = 13 then (⟨1946329443, 0, 0, 0⟩) else
      if q = 14 then (⟨2756896026, 0, 0, 0⟩) else
      if q = 15 then (⟨573753502, 0, 0, 0⟩) else
      if q = 16 then (⟨537671449, 0, 0, 0⟩) else
      if q = 17 then (⟨506099524, 0, 0, 0⟩) else
      if q = 18 then (⟨1044384200, 0, 0, 172373452⟩) else
      if q = 19 then (⟨722967998, 0, 408131673, 0⟩) else ⟨0, 0, 0, 0⟩) else
    if s = 3 then (if q = 3 then (⟨5358947242, 2370148860, 0, 0⟩) else
      if q = 4 then (⟨1355106501, 1184869145, 0, 0⟩) else
      if q = 5 then (⟨3094276746, 902513456, 0, 0⟩) else
      if q = 6 then (⟨3719850654, 382256878, 0, 0⟩) else
      if q = 7 then (⟨5704483109, 45118910, 0, 0⟩) else
      if q = 8 then (⟨5439266412, 131630301, 0, 0⟩) else
      if q = 9 then (⟨4138378559, 96107920, 0, 0⟩) else
      if q = 10 then (⟨3391586333, 78296398, 0, 0⟩) else
      if q = 11 then (⟨2596975614, 0, 77383527, 0⟩) else
      if q = 12 then (⟨2134452548, 0, 143817416, 0⟩) else
      if q = 13 then (⟨2088558093, 0, 95856750, 0⟩) else
      if q = 14 then (⟨1926121590, 0, 136006564, 0⟩) else
      if q = 15 then (⟨1655336072, 0, 92694018, 0⟩) else
      if q = 16 then (⟨1642777114, 0, 0, 0⟩) else
      if q = 17 then (⟨-2659718491, 0, 0, 0⟩) else
      if q = 18 then (⟨732730282, 0, 325673078, 0⟩) else
      if q = 19 then (⟨-243061726, 570826936, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else
    if s = 4 then (if q = 4 then (⟨7930341742, 1375936348, 0, 0⟩) else
      if q = 5 then (⟨5436822446, 1280143820, 0, 0⟩) else
      if q = 6 then (⟨4468156499, 1203509798, 596818426, 0⟩) else
      if q = 7 then (⟨3944794171, 1520602778, 406921654, 22629740⟩) else
      if q = 8 then (⟨2280958466, 1359839867, 263760837, 0⟩) else
      if q = 9 then (⟨1840012995, 1226950485, 114772774, 0⟩) else
      if q = 10 then (⟨1307175417, 1088431437, 0, 109669342⟩) else
      if q = 11 then (⟨1004133991, 954562178, 0, 0⟩) else
      if q = 12 then (⟨835176615, 663162158, 0, 0⟩) else
      if q = 13 then (⟨1216769750, 519992812, 0, 0⟩) else
      if q = 14 then (⟨1101091579, 335430877, 0, 0⟩) else
      if q = 15 then (⟨902537602, 247148983, 0, 287105094⟩) else
      if q = 16 then (⟨421634732, 591253475, 33565608, 0⟩) else
      if q = 17 then (⟨-1914902799, 179673078, 0, 0⟩) else
      if q = 18 then (⟨-368773973, 156566412, 0, 0⟩) else
      if q = 19 then (⟨-875132136, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  bonus := fun _ _ _ => 0
  target := 0

set_option maxHeartbeats 80000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem support4_margin : support4.Margin 305 := by decide +kernel

private theorem test_1_1 : segment support4 1 1 = true := by decide +kernel
private theorem test_1_2 : segment support4 1 2 = true := by decide +kernel
private theorem test_1_3 : segment support4 1 3 = true := by decide +kernel
private theorem test_1_4 : segment support4 1 4 = true := by decide +kernel
private theorem test_1_5 : segment support4 1 5 = true := by decide +kernel
private theorem test_1_6 : segment support4 1 6 = true := by decide +kernel
private theorem test_1_7 : segment support4 1 7 = true := by decide +kernel
private theorem test_1_8 : segment support4 1 8 = true := by decide +kernel
private theorem test_1_9 : segment support4 1 9 = true := by decide +kernel
private theorem test_1_10 : segment support4 1 10 = true := by decide +kernel
private theorem test_1_11 : segment support4 1 11 = true := by decide +kernel
private theorem test_1_12 : segment support4 1 12 = true := by decide +kernel
private theorem test_1_13 : segment support4 1 13 = true := by decide +kernel
private theorem test_1_14 : segment support4 1 14 = true := by decide +kernel
private theorem test_1_15 : segment support4 1 15 = true := by decide +kernel
private theorem test_1_16 : segment support4 1 16 = true := by decide +kernel
private theorem test_1_17 : segment support4 1 17 = true := by decide +kernel
private theorem test_1_18 : segment support4 1 18 = true := by decide +kernel
private theorem test_1_19 : segment support4 1 19 = true := by decide +kernel
private theorem test_1_20 : segment support4 1 20 = true := by decide +kernel
private theorem test_1_21 : segment support4 1 21 = true := by decide +kernel
private theorem test_2_2 : segment support4 2 2 = true := by decide +kernel
private theorem test_2_3 : segment support4 2 3 = true := by decide +kernel
private theorem test_2_4 : segment support4 2 4 = true := by decide +kernel
private theorem test_2_5 : segment support4 2 5 = true := by decide +kernel
private theorem test_2_6 : segment support4 2 6 = true := by decide +kernel
private theorem test_2_7 : segment support4 2 7 = true := by decide +kernel
private theorem test_2_8 : segment support4 2 8 = true := by decide +kernel
private theorem test_2_9 : segment support4 2 9 = true := by decide +kernel
private theorem test_2_10 : segment support4 2 10 = true := by decide +kernel
private theorem test_2_11 : segment support4 2 11 = true := by decide +kernel
private theorem test_2_12 : segment support4 2 12 = true := by decide +kernel
private theorem test_2_13 : segment support4 2 13 = true := by decide +kernel
private theorem test_2_14 : segment support4 2 14 = true := by decide +kernel
private theorem test_2_15 : segment support4 2 15 = true := by decide +kernel
private theorem test_2_16 : segment support4 2 16 = true := by decide +kernel
private theorem test_2_17 : segment support4 2 17 = true := by decide +kernel
private theorem test_2_18 : segment support4 2 18 = true := by decide +kernel
private theorem test_2_19 : segment support4 2 19 = true := by decide +kernel
private theorem test_2_20 : segment support4 2 20 = true := by decide +kernel
private theorem test_2_21 : segment support4 2 21 = true := by decide +kernel
private theorem test_3_3 : segment support4 3 3 = true := by decide +kernel
private theorem test_3_4 : segment support4 3 4 = true := by decide +kernel
private theorem test_3_5 : segment support4 3 5 = true := by decide +kernel
private theorem test_3_6 : segment support4 3 6 = true := by decide +kernel
private theorem test_3_7 : segment support4 3 7 = true := by decide +kernel
private theorem test_3_8 : segment support4 3 8 = true := by decide +kernel
private theorem test_3_9 : segment support4 3 9 = true := by decide +kernel
private theorem test_3_10 : segment support4 3 10 = true := by decide +kernel
private theorem test_3_11 : segment support4 3 11 = true := by decide +kernel
private theorem test_3_12 : segment support4 3 12 = true := by decide +kernel
private theorem test_3_13 : segment support4 3 13 = true := by decide +kernel
private theorem test_3_14 : segment support4 3 14 = true := by decide +kernel
private theorem test_3_15 : segment support4 3 15 = true := by decide +kernel
private theorem test_3_16 : segment support4 3 16 = true := by decide +kernel
private theorem test_3_17 : segment support4 3 17 = true := by decide +kernel
private theorem test_3_18 : segment support4 3 18 = true := by decide +kernel
private theorem test_3_19 : segment support4 3 19 = true := by decide +kernel
private theorem test_3_20 : segment support4 3 20 = true := by decide +kernel
private theorem test_3_21 : segment support4 3 21 = true := by decide +kernel
private theorem test_4_4 : segment support4 4 4 = true := by decide +kernel
private theorem test_4_5 : segment support4 4 5 = true := by decide +kernel
private theorem test_4_6 : segment support4 4 6 = true := by decide +kernel
private theorem test_4_7 : segment support4 4 7 = true := by decide +kernel
private theorem test_4_8 : segment support4 4 8 = true := by decide +kernel
private theorem test_4_9 : segment support4 4 9 = true := by decide +kernel
private theorem test_4_10 : segment support4 4 10 = true := by decide +kernel
private theorem test_4_11 : segment support4 4 11 = true := by decide +kernel
private theorem test_4_12 : segment support4 4 12 = true := by decide +kernel
private theorem test_4_13 : segment support4 4 13 = true := by decide +kernel
private theorem test_4_14 : segment support4 4 14 = true := by decide +kernel
private theorem test_4_15 : segment support4 4 15 = true := by decide +kernel
private theorem test_4_16 : segment support4 4 16 = true := by decide +kernel
private theorem test_4_17 : segment support4 4 17 = true := by decide +kernel
private theorem test_4_18 : segment support4 4 18 = true := by decide +kernel
private theorem test_4_19 : segment support4 4 19 = true := by decide +kernel
private theorem test_4_20 : segment support4 4 20 = true := by decide +kernel
private theorem test_4_21 : segment support4 4 21 = true := by decide +kernel
private theorem test_5_5 : segment support4 5 5 = true := by decide +kernel
private theorem test_5_6 : segment support4 5 6 = true := by decide +kernel
private theorem test_5_7 : segment support4 5 7 = true := by decide +kernel
private theorem test_5_8 : segment support4 5 8 = true := by decide +kernel
private theorem test_5_9 : segment support4 5 9 = true := by decide +kernel
private theorem test_5_10 : segment support4 5 10 = true := by decide +kernel
private theorem test_5_11 : segment support4 5 11 = true := by decide +kernel
private theorem test_5_12 : segment support4 5 12 = true := by decide +kernel
private theorem test_5_13 : segment support4 5 13 = true := by decide +kernel
private theorem test_5_14 : segment support4 5 14 = true := by decide +kernel
private theorem test_5_15 : segment support4 5 15 = true := by decide +kernel
private theorem test_5_16 : segment support4 5 16 = true := by decide +kernel
private theorem test_5_17 : segment support4 5 17 = true := by decide +kernel
private theorem test_5_18 : segment support4 5 18 = true := by decide +kernel
private theorem test_5_19 : segment support4 5 19 = true := by decide +kernel
private theorem test_5_20 : segment support4 5 20 = true := by decide +kernel
private theorem test_5_21 : segment support4 5 21 = true := by decide +kernel

theorem support4_checked : checked support4 = true :=
  checked_of_segments support4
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
