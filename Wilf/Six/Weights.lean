module

public import Wilf.Six.Support

/-! Split directions according to whether the p-fold multiple of a
generator is strictly below the conductor. The split changes the
available lower bound for each column without changing the height
used in the edge identities. -/

@[expose] public section
open Finset
namespace Wilf.Six
open R29 NumSgp

variable {A : Stair5} {S : NumSgp} {σ : Dir ≃ S.Gen} {p : ℕ}

noncomputable def weight (σ : Dir ≃ S.Gen) (u : V5) :=
  StairN.wt (fun i => (σ i).val) u

noncomputable def small (σ : Dir ≃ S.Gen) (p : ℕ) :=
  univ.filter (fun i => p * (σ i).val < S.cond)

noncomputable def bigCount (σ : Dir ≃ S.Gen) (p : ℕ) (u : V5) :=
  ∑ i ∈ univ \ small σ p, u i

theorem height_le_d (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    {u : V5} (hu : u ∈ A.T) : A.ht u ≤ S.d (weight σ u) := by
  have hh : (S.mult+1) * A.ht u ≤ S.cond + S.mult - 1 - weight σ u :=
    A.wt_ht (stairN_wt_gt σ) (fun _ hv => stairN_wt_le hA hv) hu
  have hw : weight σ u ≤ S.cond + S.mult - 1 := stairN_wt_le hA hu
  have h := (S.d_spec (weight σ u)).1
  by_contra! hbad
  have ht := Nat.mul_le_mul_right S.mult (show S.d (weight σ u) + 1 ≤ A.ht u from hbad)
  rw [Nat.add_mul,one_mul] at hh ht
  rw [mul_comm S.mult (A.ht u)] at hh
  omega

theorem small_depth (hp : 0 < p) {u : V5} (hu : u ≠ 0)
    (hs : supp u ⊆ small σ p) :
    p + 1 - len u ≤ S.d (weight σ u) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (supp u).card from size_pos hu)
  have hc : p * S.mult ≤ S.cond - 1 := by
    have := (mem_filter.mp (hs hi)).2
    exact (Nat.mul_le_mul_left p (Nat.le_of_succ_le (stairN_wt_gt σ i))).trans (by omega)
  have hw : p * weight σ u ≤ len u * (S.cond-1) := by
    unfold weight StairN.wt len
    rw [mul_sum,sum_mul]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : u j = 0
    · simp [hj]
    have h := (mem_filter.mp (hs (mem_supp.mpr (Nat.pos_of_ne_zero hj)))).2
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (by dsimp only; omega)
  by_contra! hbad
  have hd : len u + S.d (weight σ u) ≤ p := by omega
  have hm := Nat.mul_le_mul_left (S.d (weight σ u)) hc
  have hb := Nat.mul_le_mul_right (S.cond-1) hd
  have hf := Nat.mul_le_mul_left p (show S.cond ≤ weight σ u + S.d (weight σ u) * S.mult by
    have := (S.d_spec (weight σ u)).1
    omega)
  have hh : 1 ≤ S.cond := by have := (mem_filter.mp (hs hi)).2; omega
  have ht := Nat.mul_lt_mul_of_pos_left (show S.cond-1 < S.cond by omega) hp
  linarith only [hm,hb,hf,hw,ht]

theorem big_weight (σ : Dir ≃ S.Gen) (p : ℕ) (u : V5) :
    len u * (p*S.mult) + bigCount σ p u * (S.cond - p*S.mult) ≤ p * weight σ u := by
  unfold len bigCount weight StairN.wt
  have he : univ \ small σ p = univ.filter (fun i => i ∉ small σ p) := by ext; simp
  rw [sum_mul,he,sum_mul,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hi := Nat.mul_le_mul_left p (Nat.le_of_succ_le (stairN_wt_gt σ i))
  rw [mul_left_comm p]
  split
  next h =>
    have hle : S.cond ≤ p * (σ i).val := by simpa [small] using h
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (by dsimp only; omega)
  next =>
    rw [add_zero]
    exact Nat.mul_le_mul_left _ hi

theorem heavy_bound (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (hp : 0 < p) {u : V5} (hu : u ∈ A.T) (hb : p ≤ bigCount σ p u) :
    len u ≤ p := by
  by_contra! h
  have hw := big_weight σ p u
  have ha := Nat.mul_le_mul_right (S.cond - p*S.mult) hb
  have hl := Nat.mul_le_mul_right (p*S.mult) (show p+1 ≤ len u by omega)
  have hc := Nat.mul_le_mul_left p (show S.cond ≤ p*S.mult + (S.cond - p*S.mult) by omega)
  have hm := S.mult_pos
  have hz : weight σ u < S.cond + S.mult := by
    have := stairN_wt_le hA hu
    change weight σ u ≤ _ at this
    omega
  linarith only [Nat.mul_lt_mul_of_pos_left hz hp,hw,ha,hl,hc]

theorem big_step (σ : Dir ≃ S.Gen) (p : ℕ) (u : V5) (i : Dir) :
    bigCount σ p (addLetter u i) =
      bigCount σ p u + if i ∈ small σ p then 0 else 1 := by
  let B := univ \ small σ p
  have eq (j : Dir) (hj : j ∈ B.erase i) : addLetter u i j = u j :=
    Function.update_of_ne (mem_erase.mp hj).1 _ _
  unfold bigCount
  split
  next h =>
    rw [add_zero]
    exact sum_congr rfl fun j hj => eq j (mem_erase.mpr
      ⟨fun hji => (mem_sdiff.mp hj).2 (hji.symm ▸ h),hj⟩)
  next h =>
    have hi : i ∈ B := mem_sdiff.mpr ⟨mem_univ _,h⟩
    rw [← sum_erase_add _ _ hi,← sum_erase_add _ u hi,sum_congr rfl eq,addLetter,
      Function.update_self,add_assoc]

theorem heavy_terminal (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (hp : 0 < p) {u : V5} (hu : u ∈ A.T) (hb : p ≤ bigCount σ p u) :
    len u = p ∧ A.ht u = 0 := by
  have he : len u = p := by
    have hle : bigCount σ p u ≤ len u :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    exact le_antisymm (heavy_bound hA hp hu hb) (hb.trans hle)
  refine ⟨he,A.ht_eq_zero_of_mx ((A.mem_mx).mpr ⟨hu,fun v hv huv => ?_⟩)⟩
  have hle : bigCount σ p u ≤ bigCount σ p v := sum_le_sum (fun i _ => huv i)
  have hv' := heavy_bound hA hp hv (hb.trans hle)
  by_contra hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have lt : len u < len v := sum_lt_sum (fun j _ => huv j)
    ⟨i,mem_univ i,lt_of_le_of_ne (huv i) (Ne.symm hi)⟩
  omega

theorem heavy_miss (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (hp : 0 < p) {u : V5} (hl : p ≤ len u) (hb : p-1 ≤ bigCount σ p u) :
    univ \ small σ p ⊆ miss A u := by
  intro i hi
  refine mem_miss.mpr fun hv => ?_
  have h : p ≤ bigCount σ p (addLetter u i) := by
    rw [big_step,ite_eq_right (mem_sdiff.mp hi).2]
    omega
  have := heavy_bound hA hp hv h
  rw [len_add] at this
  omega

end Wilf.Six
