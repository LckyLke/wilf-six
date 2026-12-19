module

public import Wilf.Six.Price

@[expose] public section

namespace Wilf.Six

/-! Group the 95 local checks by support size. This decomposition
bounds the memory required for each kernel reduction. -/

private theorem join {n : ℕ} {f : ℕ → Bool} (a : f (n+1) = true)
    (b : allTo n f = true) : allTo (n+1) f = true := by
  rw [allTo,a,b]; rfl

theorem checked_of_segments (C : Plan)
    (test_1_1 : segment C 1 1 = true)
    (test_1_2 : segment C 1 2 = true)
    (test_1_3 : segment C 1 3 = true)
    (test_1_4 : segment C 1 4 = true)
    (test_1_5 : segment C 1 5 = true)
    (test_1_6 : segment C 1 6 = true)
    (test_1_7 : segment C 1 7 = true)
    (test_1_8 : segment C 1 8 = true)
    (test_1_9 : segment C 1 9 = true)
    (test_1_10 : segment C 1 10 = true)
    (test_1_11 : segment C 1 11 = true)
    (test_1_12 : segment C 1 12 = true)
    (test_1_13 : segment C 1 13 = true)
    (test_1_14 : segment C 1 14 = true)
    (test_1_15 : segment C 1 15 = true)
    (test_1_16 : segment C 1 16 = true)
    (test_1_17 : segment C 1 17 = true)
    (test_1_18 : segment C 1 18 = true)
    (test_1_19 : segment C 1 19 = true)
    (test_1_20 : segment C 1 20 = true)
    (test_1_21 : segment C 1 21 = true)
    (test_2_2 : segment C 2 2 = true)
    (test_2_3 : segment C 2 3 = true)
    (test_2_4 : segment C 2 4 = true)
    (test_2_5 : segment C 2 5 = true)
    (test_2_6 : segment C 2 6 = true)
    (test_2_7 : segment C 2 7 = true)
    (test_2_8 : segment C 2 8 = true)
    (test_2_9 : segment C 2 9 = true)
    (test_2_10 : segment C 2 10 = true)
    (test_2_11 : segment C 2 11 = true)
    (test_2_12 : segment C 2 12 = true)
    (test_2_13 : segment C 2 13 = true)
    (test_2_14 : segment C 2 14 = true)
    (test_2_15 : segment C 2 15 = true)
    (test_2_16 : segment C 2 16 = true)
    (test_2_17 : segment C 2 17 = true)
    (test_2_18 : segment C 2 18 = true)
    (test_2_19 : segment C 2 19 = true)
    (test_2_20 : segment C 2 20 = true)
    (test_2_21 : segment C 2 21 = true)
    (test_3_3 : segment C 3 3 = true)
    (test_3_4 : segment C 3 4 = true)
    (test_3_5 : segment C 3 5 = true)
    (test_3_6 : segment C 3 6 = true)
    (test_3_7 : segment C 3 7 = true)
    (test_3_8 : segment C 3 8 = true)
    (test_3_9 : segment C 3 9 = true)
    (test_3_10 : segment C 3 10 = true)
    (test_3_11 : segment C 3 11 = true)
    (test_3_12 : segment C 3 12 = true)
    (test_3_13 : segment C 3 13 = true)
    (test_3_14 : segment C 3 14 = true)
    (test_3_15 : segment C 3 15 = true)
    (test_3_16 : segment C 3 16 = true)
    (test_3_17 : segment C 3 17 = true)
    (test_3_18 : segment C 3 18 = true)
    (test_3_19 : segment C 3 19 = true)
    (test_3_20 : segment C 3 20 = true)
    (test_3_21 : segment C 3 21 = true)
    (test_4_4 : segment C 4 4 = true)
    (test_4_5 : segment C 4 5 = true)
    (test_4_6 : segment C 4 6 = true)
    (test_4_7 : segment C 4 7 = true)
    (test_4_8 : segment C 4 8 = true)
    (test_4_9 : segment C 4 9 = true)
    (test_4_10 : segment C 4 10 = true)
    (test_4_11 : segment C 4 11 = true)
    (test_4_12 : segment C 4 12 = true)
    (test_4_13 : segment C 4 13 = true)
    (test_4_14 : segment C 4 14 = true)
    (test_4_15 : segment C 4 15 = true)
    (test_4_16 : segment C 4 16 = true)
    (test_4_17 : segment C 4 17 = true)
    (test_4_18 : segment C 4 18 = true)
    (test_4_19 : segment C 4 19 = true)
    (test_4_20 : segment C 4 20 = true)
    (test_4_21 : segment C 4 21 = true)
    (test_5_5 : segment C 5 5 = true)
    (test_5_6 : segment C 5 6 = true)
    (test_5_7 : segment C 5 7 = true)
    (test_5_8 : segment C 5 8 = true)
    (test_5_9 : segment C 5 9 = true)
    (test_5_10 : segment C 5 10 = true)
    (test_5_11 : segment C 5 11 = true)
    (test_5_12 : segment C 5 12 = true)
    (test_5_13 : segment C 5 13 = true)
    (test_5_14 : segment C 5 14 = true)
    (test_5_15 : segment C 5 15 = true)
    (test_5_16 : segment C 5 16 = true)
    (test_5_17 : segment C 5 17 = true)
    (test_5_18 : segment C 5 18 = true)
    (test_5_19 : segment C 5 19 = true)
    (test_5_20 : segment C 5 20 = true)
    (test_5_21 : segment C 5 21 = true)
    : checked C = true := by
  have verified_1 : allTo 20 (fun q => segment C 1 (1+q)) = true :=
    (@join 19 (fun q => segment C 1 (1+q)) test_1_21
       (@join 18 (fun q => segment C 1 (1+q)) test_1_20
       (@join 17 (fun q => segment C 1 (1+q)) test_1_19
       (@join 16 (fun q => segment C 1 (1+q)) test_1_18
       (@join 15 (fun q => segment C 1 (1+q)) test_1_17
       (@join 14 (fun q => segment C 1 (1+q)) test_1_16
       (@join 13 (fun q => segment C 1 (1+q)) test_1_15
       (@join 12 (fun q => segment C 1 (1+q)) test_1_14
       (@join 11 (fun q => segment C 1 (1+q)) test_1_13
       (@join 10 (fun q => segment C 1 (1+q)) test_1_12
       (@join 9 (fun q => segment C 1 (1+q)) test_1_11
       (@join 8 (fun q => segment C 1 (1+q)) test_1_10
       (@join 7 (fun q => segment C 1 (1+q)) test_1_9
       (@join 6 (fun q => segment C 1 (1+q)) test_1_8
       (@join 5 (fun q => segment C 1 (1+q)) test_1_7
       (@join 4 (fun q => segment C 1 (1+q)) test_1_6
       (@join 3 (fun q => segment C 1 (1+q)) test_1_5
       (@join 2 (fun q => segment C 1 (1+q)) test_1_4
       (@join 1 (fun q => segment C 1 (1+q)) test_1_3
       (@join 0 (fun q => segment C 1 (1+q)) test_1_2
       test_1_1))))))))))))))))))))
  have verified_2 : allTo 19 (fun q => segment C 2 (2+q)) = true :=
    (@join 18 (fun q => segment C 2 (2+q)) test_2_21
       (@join 17 (fun q => segment C 2 (2+q)) test_2_20
       (@join 16 (fun q => segment C 2 (2+q)) test_2_19
       (@join 15 (fun q => segment C 2 (2+q)) test_2_18
       (@join 14 (fun q => segment C 2 (2+q)) test_2_17
       (@join 13 (fun q => segment C 2 (2+q)) test_2_16
       (@join 12 (fun q => segment C 2 (2+q)) test_2_15
       (@join 11 (fun q => segment C 2 (2+q)) test_2_14
       (@join 10 (fun q => segment C 2 (2+q)) test_2_13
       (@join 9 (fun q => segment C 2 (2+q)) test_2_12
       (@join 8 (fun q => segment C 2 (2+q)) test_2_11
       (@join 7 (fun q => segment C 2 (2+q)) test_2_10
       (@join 6 (fun q => segment C 2 (2+q)) test_2_9
       (@join 5 (fun q => segment C 2 (2+q)) test_2_8
       (@join 4 (fun q => segment C 2 (2+q)) test_2_7
       (@join 3 (fun q => segment C 2 (2+q)) test_2_6
       (@join 2 (fun q => segment C 2 (2+q)) test_2_5
       (@join 1 (fun q => segment C 2 (2+q)) test_2_4
       (@join 0 (fun q => segment C 2 (2+q)) test_2_3
       test_2_2)))))))))))))))))))
  have verified_3 : allTo 18 (fun q => segment C 3 (3+q)) = true :=
    (@join 17 (fun q => segment C 3 (3+q)) test_3_21
       (@join 16 (fun q => segment C 3 (3+q)) test_3_20
       (@join 15 (fun q => segment C 3 (3+q)) test_3_19
       (@join 14 (fun q => segment C 3 (3+q)) test_3_18
       (@join 13 (fun q => segment C 3 (3+q)) test_3_17
       (@join 12 (fun q => segment C 3 (3+q)) test_3_16
       (@join 11 (fun q => segment C 3 (3+q)) test_3_15
       (@join 10 (fun q => segment C 3 (3+q)) test_3_14
       (@join 9 (fun q => segment C 3 (3+q)) test_3_13
       (@join 8 (fun q => segment C 3 (3+q)) test_3_12
       (@join 7 (fun q => segment C 3 (3+q)) test_3_11
       (@join 6 (fun q => segment C 3 (3+q)) test_3_10
       (@join 5 (fun q => segment C 3 (3+q)) test_3_9
       (@join 4 (fun q => segment C 3 (3+q)) test_3_8
       (@join 3 (fun q => segment C 3 (3+q)) test_3_7
       (@join 2 (fun q => segment C 3 (3+q)) test_3_6
       (@join 1 (fun q => segment C 3 (3+q)) test_3_5
       (@join 0 (fun q => segment C 3 (3+q)) test_3_4
       test_3_3))))))))))))))))))
  have verified_4 : allTo 17 (fun q => segment C 4 (4+q)) = true :=
    (@join 16 (fun q => segment C 4 (4+q)) test_4_21
       (@join 15 (fun q => segment C 4 (4+q)) test_4_20
       (@join 14 (fun q => segment C 4 (4+q)) test_4_19
       (@join 13 (fun q => segment C 4 (4+q)) test_4_18
       (@join 12 (fun q => segment C 4 (4+q)) test_4_17
       (@join 11 (fun q => segment C 4 (4+q)) test_4_16
       (@join 10 (fun q => segment C 4 (4+q)) test_4_15
       (@join 9 (fun q => segment C 4 (4+q)) test_4_14
       (@join 8 (fun q => segment C 4 (4+q)) test_4_13
       (@join 7 (fun q => segment C 4 (4+q)) test_4_12
       (@join 6 (fun q => segment C 4 (4+q)) test_4_11
       (@join 5 (fun q => segment C 4 (4+q)) test_4_10
       (@join 4 (fun q => segment C 4 (4+q)) test_4_9
       (@join 3 (fun q => segment C 4 (4+q)) test_4_8
       (@join 2 (fun q => segment C 4 (4+q)) test_4_7
       (@join 1 (fun q => segment C 4 (4+q)) test_4_6
       (@join 0 (fun q => segment C 4 (4+q)) test_4_5
       test_4_4)))))))))))))))))
  have verified_5 : allTo 16 (fun q => segment C 5 (5+q)) = true :=
    (@join 15 (fun q => segment C 5 (5+q)) test_5_21
       (@join 14 (fun q => segment C 5 (5+q)) test_5_20
       (@join 13 (fun q => segment C 5 (5+q)) test_5_19
       (@join 12 (fun q => segment C 5 (5+q)) test_5_18
       (@join 11 (fun q => segment C 5 (5+q)) test_5_17
       (@join 10 (fun q => segment C 5 (5+q)) test_5_16
       (@join 9 (fun q => segment C 5 (5+q)) test_5_15
       (@join 8 (fun q => segment C 5 (5+q)) test_5_14
       (@join 7 (fun q => segment C 5 (5+q)) test_5_13
       (@join 6 (fun q => segment C 5 (5+q)) test_5_12
       (@join 5 (fun q => segment C 5 (5+q)) test_5_11
       (@join 4 (fun q => segment C 5 (5+q)) test_5_10
       (@join 3 (fun q => segment C 5 (5+q)) test_5_9
       (@join 2 (fun q => segment C 5 (5+q)) test_5_8
       (@join 1 (fun q => segment C 5 (5+q)) test_5_7
       (@join 0 (fun q => segment C 5 (5+q)) test_5_6
       test_5_5))))))))))))))))
  exact
    (@join 3 (fun i => allTo (20-i) fun q => segment C (i+1) (i+1+q)) verified_5
       (@join 2 (fun i => allTo (20-i) fun q => segment C (i+1) (i+1+q)) verified_4
       (@join 1 (fun i => allTo (20-i) fun q => segment C (i+1) (i+1+q)) verified_3
       (@join 0 (fun i => allTo (20-i) fun q => segment C (i+1) (i+1+q)) verified_2
       verified_1))))

end Wilf.Six
