module

public import Mathlib
public import Wilf.Five.Jall
public import Wilf.ThreeE
public import Wilf.Six.Price

@[expose] public section

/-!
This file derives the semigroup inequality from a local certificate.
Wilf.Six.Assembly constructs such certificates from numerical plans and row bounds.
-/

open Finset
namespace Wilf.Six
open NumSgp

def levels : Finset ℕ := Ico 1 27

def squares (x : ℕ → ℝ) : ℝ := ∑ j ∈ levels, x j ^ 2

def reward (x : ℕ → ℝ) (b : ℕ) : ℝ :=
  ∑ j ∈ levels, if j ≤ b then x j else 0

noncomputable def localValue (x : ℕ → ℝ) (b H : ℕ) : ℝ :=
  (b : ℝ) * (min H 4 : ℕ) + reward x b - (2 + squares x / 2)

/-- Rows are measured after division by 20,000,000,000. Multipliers are absorbed
    in the rows. The last condition controls the total constant term. -/
structure Certificate (A : Stair5) where
  x : ℕ → ℝ
  rows : Finset ℕ
  term : ℕ → V5 → ℝ
  rhs : ℕ → ℝ
  lower : ∀ i ∈ rows, rhs i ≤ ∑ y ∈ A.T.erase 0, term i y
  point : ∀ y ∈ A.T.erase 0, (∑ i ∈ rows, term i y) ≤ localValue x (A.mu y) (A.ht y)
  constant : squares x / 2 + 3/2 <
    ∑ i ∈ rows, rhs i

theorem c2 (n : ℕ) : (Stair.C2 n : ℝ) = n * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp [Stair.C2]
  | succ n ih =>
    rw [Stair.C2_succ, Nat.cast_add, ih, Nat.cast_succ]
    ring

/-- The selected layers contain at most the total line mass. -/
theorem layers_total (A : Stair5) : (∑ j ∈ levels, A.Ka j) ≤ 5*A.T.card := by
  rw [← A.sum_mu]
  simp only [StairN.Ka,card_filter]
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  rw [← card_filter]
  have sub : levels.filter (fun j => j ≤ A.mu u) ⊆ Ico 1 (A.mu u + 1) := by
    intro j hj
    obtain ⟨hl,hu⟩ := mem_filter.mp hj
    exact mem_Ico.mpr ⟨(mem_Ico.mp hl).1, Nat.lt_succ_of_le hu⟩
  simpa only [Nat.card_Ico,Nat.add_sub_cancel] using card_le_card sub

theorem one_level (m : ℝ) (x : ℝ) (l : ℕ) :
    m * (l*x - m*x^2/2) - (l : ℝ)/2 ≤ (Stair.C2 l : ℝ) := by
  rw [c2]
  linarith only [sq_nonneg ((l : ℝ)-m*x)]

theorem distinct_bound (A : Stair5) (x : ℕ → ℝ) (hm : 16 ≤ (A.T.card : ℝ)) :
    (∑ y ∈ A.T, reward x (A.mu y)) - A.T.card*squares x/2 -
      5/2 ≤ (A.Ja 27 : ℝ) / A.T.card := by
  have hp : (0 : ℝ) < A.T.card := by linarith only [hm]
  have ht := sum_le_sum (s := levels) fun j _ => one_level A.T.card (x j) (A.Ka j)
  have he : (∑ y ∈ A.T, reward x (A.mu y)) = ∑ j ∈ levels, (A.Ka j : ℝ)*x j := by
    unfold reward
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  have hc : (∑ j ∈ levels, (A.Ka j : ℝ)) ≤ 5*A.T.card := by exact_mod_cast layers_total A
  simp only [sum_sub_distrib, ← sum_div, ← mul_sum] at ht
  rw [he, StairN.Ja, Nat.cast_sum]
  apply (le_div_iff₀ hp).mpr
  change _ ≤ ∑ j ∈ levels, (Stair.C2 (A.Ka j) : ℝ)
  unfold squares
  linarith only [ht,hc]

theorem mu_zero (A : Stair5) : A.mu 0 = 0 := by
  have hf : (univ.filter fun i => Function.update (0 : V5) i ((0 : V5) i + 1) ∉ A.T) = ∅ := by
    ext i
    simp [A.unit i]
  unfold StairN.mu
  rw [hf, sum_empty]

theorem price_bound (A : Stair5) (C : Certificate A) :
    (∑ i ∈ C.rows, C.rhs i) ≤ (A.Q : ℝ) + (∑ y ∈ A.T, reward C.x (A.mu y))
      - ((A.T.card : ℝ)-1) * (2 + squares C.x/2) := by
  have hp := sum_le_sum C.lower
  rw [sum_comm] at hp
  have ht := le_trans hp (sum_le_sum C.point)
  let f := fun y : V5 => (A.mu y : ℝ) * (A.ht y : ℝ) + reward C.x (A.mu y)
  have he : (∑ y ∈ A.T.erase 0, f y) = (A.Q : ℝ) + ∑ y ∈ A.T, reward C.x (A.mu y) := by
    have hz : f 0 = 0 := by
      simp only [f, mu_zero, Nat.cast_zero, zero_mul, zero_add]
      apply sum_eq_zero
      intro j hj
      have := (mem_Ico.mp hj).1
      simp [show ¬ j ≤ 0 by omega]
    rw [← add_zero (∑ y ∈ A.T.erase 0, f y), ← hz, sum_erase_add _ _ A.zero,
        StairN.Q_eq_sum_mu, Nat.cast_sum]
    simp only [f, sum_add_distrib, Nat.cast_mul]
  have hcard : ((A.T.erase 0).card : ℝ) = (A.T.card : ℝ)-1 := by
    rw [card_erase_of_mem A.zero, Nat.cast_sub (card_pos.mpr ⟨0,A.zero⟩), Nat.cast_one]
  refine ht.trans ?_
  unfold localValue
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, ← he]
  refine sub_le_sub ?_ le_rfl
  refine sum_le_sum fun y _ => add_le_add ?_ le_rfl
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left _ _)) (by positivity)


theorem combined (A : Stair5) (C : Certificate A) (hm : 16 ≤ (A.T.card : ℝ)) :
    -1 + 2*((A.T.card : ℝ)-1) <
      (A.Q : ℝ) + (A.Ja 27 : ℝ) / A.T.card := by
  linarith only [C.constant, price_bound A C, distinct_bound A C.x hm]

theorem exact_dst {S : NumSgp} {σ : Fin 5 ≃ S.Gen} {A : Stair5}
    (hA : ∀ v, v ∈ A.T ↔ S.Can (upN σ v)) :
    (A.Dst (fun i => (σ i).1) (S.cond + S.mult - 1) : ℝ) =
      S.mult * (6 * (S.left.card : ℝ) - S.cond + 2*((S.mult : ℝ)-1)) := by
  have hm := S.mult_pos
  have hM : ∀ u ∈ A.T, StairN.wt (fun i => (σ i).1) u ≤ S.cond + S.mult - 1 :=
    fun u hu => stairN_wt_le hA hu
  have hR := A.reflect hM
  rw [stairN_sum_wt hA, stairN_card hA] at hR
  have hr := congrArg Nat.cast (α := ℕ) (β := ℝ) hR
  have hs := congrArg Nat.cast (α := ℕ) (β := ℝ) S.selmer
  push_cast [Nat.cast_sub (show 1 ≤ S.mult by omega),
    Nat.cast_sub (show 1 ≤ S.cond + S.mult by omega)] at hr hs
  linarith only [hr,hs]

/-- Apply the bounds to a canonical Apéry staircase. -/
theorem integer_bound {S : NumSgp} {σ : Fin 5 ≃ S.Gen} {A : Stair5}
    (hA : ∀ v, v ∈ A.T ↔ S.Can (upN σ v)) (hm : 16 ≤ S.mult)
    (C : Certificate A) : S.WilfIneq := by
  have hpos : (0 : ℝ) < S.mult := by exact_mod_cast S.mult_pos
  have hm' : (16 : ℝ) ≤ S.mult := by exact_mod_cast hm
  have hcard := stairN_card hA
  have h₁ := combined A C (by rw [hcard]; exact hm')
  rw [hcard] at h₁
  have h₂ := stairN_dst_ge_Ja hA 27
  rw [hcard] at h₂
  have h₃ := Nat.cast_le (α := ℝ) |>.mpr h₂
  rw [exact_dst hA, Nat.cast_add, Nat.cast_mul] at h₃
  have h₄ : (A.Q : ℝ) + (A.Ja 27 : ℝ) / S.mult ≤
      6 * (S.left.card : ℝ) - S.cond + 2*((S.mult : ℝ)-1) := by
    field_simp
    linarith only [h₃]
  have h₅ : (S.cond : ℝ) < 6*S.left.card + 1 := by linarith only [h₁,h₄]
  have h₆ : S.cond < 6*S.left.card + 1 := by exact_mod_cast h₅
  rw [WilfIneq, card_gen_eq σ]
  omega

end Wilf.Six
