module

public import Wilf.Six.Rank
public import Wilf.Six.Flow
public import Wilf.Six.Capacity
public import Wilf.Six.Bridge

@[expose] public section
open Finset
namespace Wilf.Six
open R29

/-- The five edges from the origin account for all words of length one. -/
theorem letter_bound (A : Stair5) (z : ℤ) :
    5*z ≤ ∑ u ∈ pts A, if (profile A u).l = 1 then z else 0 := by
  let f : Tariff := fun _ l _ => if l = 1 then z else 0
  have h := balance_nonneg A (f := f) (g := fun _ _ _ => 0)
    (fun _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl)
  have hz : balance f (fun _ _ _ => 0) (profile A 0) = -(5*z) := by
    simp [balance, profile, f]
  rw [← sum_erase_add _ _ A.zero,hz,← sub_eq_add_neg,sub_nonneg] at h
  refine h.trans_eq (sum_congr rfl fun u hu => ?_)
  have hp := size_pos (mem_erase.mp hu).1
  have hf := mass_feasible A u
  unfold feasible at hf
  by_cases e : len u = 1
  · have hs : suppSize u = 1 := by omega
    simp [balance,profile,f,e,hs]
  · have hl : len u ≠ 0 := by omega
    simp [balance,profile,f,e,hl]

theorem raw_bound (A : Stair5) {p : Dir → ℕ} (tile : A.Tile p A.T.card)
    (hr : 5 ≤ ∑ u ∈ pts A, rankVal 2 (suppSize u) (inn A u).card (out A u).card)
    (C : Plan) (hL : C.L 0 = 0)
    (hg : C.target ≤ ∑ u ∈ pts A, C.graph (profile A u)) :
    C.rhs A.T.card ≤ ∑ u ∈ pts A, C.cost (profile A u) := by
  have e0 : ((A.T.card : ℤ)-1)*C.mass = ∑ _u ∈ pts A, C.mass := by
    rw [sum_const,nsmul_eq_mul,pts,card_erase_of_mem A.zero,
        Nat.cast_sub (card_pos.mpr ⟨0,A.zero⟩),Nat.cast_one]
  have e1 := letter_bound A C.letters
  have e2 := lines_bound A C hL
  have e3 := mul_le_mul_of_nonneg_right (shift_bound A tile) (show (0:ℤ) ≤ C.shift by positivity)
  have e4 := mul_le_mul_of_nonneg_right (step_bound A tile) (show (0:ℤ) ≤ C.step by positivity)
  have e5 := flow_nonneg A C
  have e6 := layer_nonneg A C 1 (by decide) (by decide)
  have e7 := layer_nonneg A C 2 (by decide) (by decide)
  have e8 := layer_nonneg A C 3 (by decide) (by decide)
  have e9 := mul_le_mul_of_nonneg_right hr (show (0:ℤ) ≤ C.rank by positivity)
  rw [sum_mul] at e3 e4 e9
  simp only [Plan.rhs, Plan.cost, sum_add_distrib, profile] at hg e1 e2 e5 e6 e7 e8 ⊢
  linarith only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,hg]

namespace Plan

noncomputable def xR (C : Plan) (j : ℕ) : ℝ := (C.x j : ℝ)/100000

theorem sum26_eq (f : ℕ → ℕ) : sum26 f = ∑ j ∈ levels, f j := by
  have h := sum_range_add_sum_Ico f (show 1 ≤ 27 by decide)
  norm_num [sum_range_succ] at h
  unfold sum26 levels
  omega

theorem sq_eq (C : Plan) : squares C.xR = (C.sq : ℝ)/10000000000 := by
  rw [sq,sum26_eq,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun j _ => ?_
  simp only [xR,Nat.cast_pow]
  ring

theorem credit_eq (C : Plan) (b : ℕ) : reward C.xR b = (C.credit b : ℝ)/100000 := by
  rw [credit,sum26_eq,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [xR]

theorem real_point (C : Plan) (A : Stair5) (u : V5) (hg : C.Good (profile A u)) :
    (C.cost (profile A u) : ℝ)/20000000000 ≤ localValue C.xR (A.mu u) (A.ht u) := by
  have h : (C.cost (profile A u) : ℝ) ≤ C.limit (profile A u) := by
    exact_mod_cast (show C.cost (profile A u) ≤ C.limit (profile A u) from hg)
  rw [limit,mu_profile] at h
  rw [localValue,credit_eq,sq_eq]
  have e : (profile A u).h = min (A.ht u) 4 := rfl
  rw [e] at h
  push_cast at h ⊢
  linarith only [h]

theorem real_constant (C : Plan) (m : ℕ) (h : C.Margin m) :
    squares C.xR / 2 + 3/2 < (C.rhs m : ℝ) / 20000000000 := by
  have h' : (C.sq : ℝ) + 30000000000 < C.rhs m := by
    unfold Margin at h
    exact_mod_cast h
  rw [sq_eq]
  linarith only [h']

end Plan

noncomputable def supply (A : Stair5) {p : Dir → ℕ} (tile : A.Tile p A.T.card)
    (hr : 5 ≤ ∑ u ∈ pts A, rankVal 2 (suppSize u) (inn A u).card (out A u).card)
    (C : Plan) (hL : C.L 0 = 0)
    (hg : C.target ≤ ∑ u ∈ pts A, C.graph (profile A u))
    (hpoint : ∀ u ∈ pts A, C.Good (profile A u))
    (hm : C.Margin A.T.card) : Certificate A where
  x := C.xR
  rows := {0}
  term := fun _ u => (C.cost (profile A u) : ℝ) / 20000000000
  rhs := fun _ => (C.rhs A.T.card : ℝ) / 20000000000
  lower := by
    intro i _
    rw [← sum_div,← Int.cast_sum]
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr (raw_bound A tile hr C hL hg)) (by norm_num)
  point := by
    intro u hu
    rw [sum_singleton]
    exact C.real_point A u (hpoint u hu)
  constant := by
    rw [sum_singleton]
    exact C.real_constant _ hm

end Wilf.Six
