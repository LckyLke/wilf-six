module

public import Wilf.Six.Labels

/-! Identities on a fixed support, including weighted incoming
edges and exact height layers. -/

@[expose] public section
open Finset
namespace Wilf.Six
open R29

theorem incoming_mass (u : V5) :
    (∑ i, if 0 < u i then (u i : ℤ)-1 else 0) = (len u : ℤ) - suppSize u := by
  rw [← sum_filter]
  change (∑ i ∈ supp u, ((u i : ℤ)-1)) = _
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← Nat.cast_sum,len_supp,size_supp]

theorem outgoing_mass (A : Stair5) (u : V5) :
    (∑ i, if addLetter u i ∈ A.T then (u i : ℤ) else 0) =
      (len u : ℤ) - massD A u := by
  rw [eq_sub_iff_add_eq,massD,miss,sum_filter,Nat.cast_sum,← sum_add_distrib,len,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : addLetter u i ∈ A.T <;> simp [h]

theorem weighted (A : Stair5) (Z : Finset Dir) (f g : V5 → ℤ)
    (step : ∀ u i, addLetter u i ∈ A.T → g (addLetter u i) ≤ f u) :
    (∑ v ∈ pts A, if supp v = Z then ((len v : ℤ)-suppSize v)*g v else 0) ≤
      ∑ u ∈ pts A, if supp u = Z then ((len u : ℤ)-massD A u)*f u else 0 := by
  rw [nz_sum (by simp),nz_sum (by simp)]
  let L := fun i v => if supp v = Z then ((v i : ℤ)-1)*g v else 0
  have he : ∀ v, (if supp v = Z then ((len v : ℤ)-suppSize v)*g v else 0) =
      ∑ i, if 0 < v i then L i v else 0 := by
    intro v
    by_cases h : supp v = Z
    · simp only [L,h,↓reduceIte,← incoming_mass v,sum_mul,ite_mul,zero_mul]
    · simp [L,h]
  have hr : ∀ u, (if supp u = Z then ((len u : ℤ)-massD A u)*f u else 0) =
      ∑ i, if addLetter u i ∈ A.T then (if supp u = Z then (u i : ℤ)*f u else 0) else 0 := by
    intro u
    by_cases h : supp u = Z
    · simp only [h,↓reduceIte,← outgoing_mass A u,sum_mul,ite_mul,zero_mul]
    · simp [h]
  simp only [he,hr]
  rw [sum_comm,sum_comm (s := A.T)]
  refine sum_le_sum fun i _ => ?_
  rw [← reindex A i (L i)]
  refine sum_le_sum fun u _ => ?_
  by_cases hu : addLetter u i ∈ A.T
  · have hi : addLetter u i i = u i + 1 := Function.update_self _ _ _
    simp only [L,hu,↓reduceIte,hi,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    by_cases h : 0 < u i
    · rw [supp_add,insert_eq_of_mem (mem_supp.mpr h)]
      split
      · exact mul_le_mul_of_nonneg_left (step u i hu) (by positivity)
      · exact le_rfl
    · simp [show u i = 0 by omega]
  · simp [hu]

theorem weighted_eq (A : Stair5) (Z : Finset Dir) (f g : V5 → ℤ)
    (step : ∀ u i, g (addLetter u i) = f u) :
    (∑ v ∈ pts A, if supp v = Z then ((len v : ℤ)-suppSize v)*g v else 0) =
      ∑ u ∈ pts A, if supp u = Z then ((len u : ℤ)-massD A u)*f u else 0 := by
  refine le_antisymm (weighted A Z f g (fun u i _ => (step u i).le)) ?_
  have h := weighted A Z (fun u => -f u) (fun u => -g u)
    (fun u i _ => (congrArg Neg.neg (step u i)).le)
  have hn {p : Prop} [Decidable p] (x : ℤ) : (if p then -x else 0) = -(if p then x else 0) := by
    split <;> simp
  simpa only [mul_neg,hn,sum_neg_distrib,neg_le_neg_iff] using h

theorem position_eq (A : Stair5) (Z : Finset Dir) :
    (∑ u ∈ pts A, if supp u = Z then (suppSize u : ℤ) - massD A u else 0) = 0 := by
  have h := weighted_eq A Z (fun _ => 1) (fun _ => 1) (fun _ _ => rfl)
  symm at h
  rw [← sub_eq_zero] at h
  refine Eq.trans ?_ h
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  split <;> ring

theorem old_eq (A : Stair5) (Z : Finset Dir) (q : ℕ) :
    (∑ v ∈ pts A, if dest Z q v then ((q:ℤ)+1-Z.card) else 0) =
      ∑ u ∈ pts A, if supp u = Z ∧ len u = q then (len u : ℤ)-massD A u else 0 := by
  have h := weighted_eq A Z (fun u => if len u = q then 1 else 0)
    (fun v => if len v = q+1 then 1 else 0) (by intro u i; simp)
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun u _ => ?_
    by_cases hs : supp u = Z <;> by_cases he : len u = q+1 <;>
      simp [dest,hs,he,← size_supp]
  · refine sum_congr rfl fun u _ => ?_
    by_cases hs : supp u = Z <;> by_cases he : len u = q <;> simp [hs,he]

theorem height_bound (A : Stair5) (Z : Finset Dir) (j : ℕ) :
    0 ≤ ∑ u ∈ pts A, if supp u = Z then
      (if j ≤ A.ht u then (suppSize u : ℤ) else 0) -
      (if A.ht u = j then (len u : ℤ) else 0) else 0 := by
  have hh := weighted A Z (fun u => if j < A.ht u then 1 else 0)
    (fun v => if j ≤ A.ht v then 1 else 0) (by
      intro u i hi
      have := ht_step A hi
      split_ifs <;> omega)
  rw [← sub_nonneg,← sum_sub_distrib] at hh
  refine hh.trans (sum_le_sum fun u _ => ?_)
  split_ifs <;> omega

/-- A fresh addition and the last positive position lie on the same line.
    This identity keeps the direction as well as the support. -/
theorem fresh_eq (A : Stair5) (Z : Finset Dir) (hZ : 2 ≤ Z.card) (i : Dir) :
    (∑ u ∈ pts A, if u i = 0 ∧ addLetter u i ∈ A.T ∧ insert i (supp u) = Z
        then (1:ℤ) else 0) =
      ∑ u ∈ pts A, if supp u = Z ∧ i ∈ inn A u then 1 else 0 := by
  have hn : insert i (supp (0 : V5)) ≠ Z := by
    have hz : supp (0 : V5) = ∅ := by ext; simp
    intro he
    rw [← he,hz,insert_empty_eq,card_singleton] at hZ
    omega
  rw [nz_sum (by simp [hn]),nz_sum (by simp)]
  have he := reindex A i (fun v => if supp v = Z then (1:ℤ) else 0)
  rw [← sub_eq_zero,← sum_sub_distrib] at he ⊢
  refine Eq.trans ?_ he
  refine sum_congr rfl fun u _ => ?_
  rw [supp_add]
  by_cases hi : 0 < u i
  · rw [insert_eq_of_mem (mem_supp.mpr hi)]
    by_cases hz : supp u = Z <;> by_cases ht : addLetter u i ∈ A.T <;>
      simp [hi,hi.ne',hz,ht]
  · have hh : u i = 0 := by omega
    by_cases hz : insert i (supp u) = Z <;> by_cases ht : addLetter u i ∈ A.T <;>
      simp [hh,hz,ht]

end Wilf.Six
