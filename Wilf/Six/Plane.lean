module

public import Wilf.Six.Step

/-!
The plane row counts missing pairs of directions. Double reindexing
counts simultaneous extensions. If both single additions exist but
their sum is missing, its canonical representative avoids both letters.
-/

@[expose] public section
open Finset
namespace Wilf.Six
open R29

theorem commute (u : V5) (i j : Dir) :
    addLetter (addLetter u i) j = addLetter (addLetter u j) i := by
  by_cases he : i = j
  · rw [he]
  ext k
  by_cases hi : k = i
  · subst k
    simp [addLetter,he]
  by_cases hj : k = j <;> simp [addLetter,hi,hj,he,Ne.symm he]

theorem before (u : V5) (i : Dir) : u ≤ addLetter u i := by
  intro j
  by_cases he : j = i <;> simp [addLetter,he]

theorem cancel_letter {u v : V5} {i : Dir} (h : addLetter u i = addLetter v i) : u = v := by
  ext j
  have hh := congrFun h j
  by_cases he : j = i <;> simpa [addLetter,he] using hh

def corners (A : Stair5) (i j : Dir) :=
  A.T.filter fun u => addLetter u i ∈ A.T ∧ addLetter u j ∈ A.T ∧
    addLetter (addLetter u i) j ∉ A.T

theorem corners_bound {A : Stair5} {p : Dir → ℕ} {m : ℕ} (tile : A.Tile p m) (i j : Dir) :
    #(corners A i j) ≤ #(A.T.filter fun u => u i = 0 ∧ u j = 0) := by
  let g := fun u => addLetter (addLetter u i) j
  have pred (u) (hu : u ∈ corners A i j) :
      g u ∉ A.T ∧ g u i ≠ 0 ∧ g u j ≠ 0 ∧
      Function.update (g u) i (g u i - 1) ∈ A.T ∧
      Function.update (g u) j (g u j - 1) ∈ A.T := by
    obtain ⟨_,hi,hj,hn⟩ := mem_filter.mp hu
    refine ⟨hn,?_,?_,?_,?_⟩
    · simp only [g,commute u i j]
      simp [addLetter]
    · simp [g,addLetter]
    · unfold g
      rw [commute u i j]
      simpa only [addLetter,Function.update_self,Nat.add_sub_cancel,
        Function.update_idem,Function.update_eq_self] using hj
    · simpa only [g,addLetter,Function.update_self,Nat.add_sub_cancel,
        Function.update_idem,Function.update_eq_self] using hi
  choose f hf he using fun u => tile.rep (g u)
  refine card_le_card_of_injOn f (fun u hu => ?_) (fun u hu v hv e => ?_)
  · obtain ⟨hn,hi,hj,ha,hb⟩ := pred _ hu
    exact mem_filter.mpr ⟨hf u,tile.rep_zero hn (hf u) (he u) hi ha,
      tile.rep_zero hn (hf u) (he u) hj hb⟩
  · obtain ⟨_,hi,_,ha,_⟩ := pred _ hu
    obtain ⟨_,hj,_,hb,_⟩ := pred _ hv
    have hg := tile.eq_of_pred hi hj ha hb (by rw [← he u,← he v,e])
    exact cancel_letter (cancel_letter hg)

theorem reindex_pair (A : Stair5) {i j : Dir} (hne : i ≠ j) :
    (∑ u ∈ A.T, if addLetter (addLetter u i) j ∈ A.T then (1:ℤ) else 0) =
      ∑ u ∈ A.T, if 0 < u i ∧ 0 < u j then 1 else 0 := by
  have h := reindex A i (fun u => if addLetter u j ∈ A.T then (1:ℤ) else 0)
  have k := reindex A j (fun u => if 0 < u i then (1:ℤ) else 0)
  refine Eq.trans ?_ (h.trans (Eq.trans ?_ (k.trans ?_)))
  · refine sum_congr rfl fun u _ => ?_
    have hp : addLetter (addLetter u i) j ∈ A.T → addLetter u i ∈ A.T :=
      fun hh => A.down hh (before _ _)
    split_ifs <;> first | rfl | tauto
  · refine sum_congr rfl fun u _ => ?_
    have he : addLetter u j i = u i := Function.update_of_ne hne _ _
    rw [he]
    split_ifs <;> rfl
  · refine sum_congr rfl fun u _ => ?_
    split_ifs <;> first | rfl | tauto

def planeRow (A : Stair5) (i j : Dir) (u : V5) : ℤ :=
  (if u i = 0 ∧ u j = 0 then 2 else 0) -
    (if i ∈ miss A u ∧ j ∈ miss A u then 1 else 0)

private theorem inclusion (P Q : Prop) [Decidable P] [Decidable Q] :
    (if ¬P ∧ ¬Q then (1:ℤ) else 0) = 1 - (if P then 1 else 0) -
      (if Q then 1 else 0) + (if P ∧ Q then 1 else 0) := by
  by_cases hp : P <;> by_cases hq : Q <;> norm_num [hp,hq]

theorem plane_bound {A : Stair5} {p : Dir → ℕ} {m : ℕ} (tile : A.Tile p m)
    {i j : Dir} (hne : i ≠ j) : -2 ≤ ∑ u ∈ pts A, planeRow A i j u := by
  have hc : (∑ u ∈ A.T, if addLetter u i ∈ A.T ∧ addLetter u j ∈ A.T ∧
        addLetter (addLetter u i) j ∉ A.T then (1:ℤ) else 0) ≤
      ∑ u ∈ A.T, if u i = 0 ∧ u j = 0 then 1 else 0 := by
    simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact Int.ofNat_le.mpr (corners_bound tile i j)
  have he (u : V5) :
      (if addLetter u i ∈ A.T ∧ addLetter u j ∈ A.T ∧
        addLetter (addLetter u i) j ∉ A.T then (1:ℤ) else 0) =
      (if addLetter u i ∈ A.T ∧ addLetter u j ∈ A.T then 1 else 0) -
        (if addLetter (addLetter u i) j ∈ A.T then 1 else 0) := by
    by_cases h : addLetter (addLetter u i) j ∈ A.T
    · have h1 := A.down h (before _ _)
      have h' := h
      rw [commute] at h'
      have h2 := A.down h' (before _ _)
      simp [h,h1,h2]
    · simp [h]
  have h0 (u : V5) :
      (if u i = 0 ∧ u j = 0 then (1:ℤ) else 0) =
      1 - (if 0 < u i then 1 else 0) - (if 0 < u j then 1 else 0) +
        (if 0 < u i ∧ 0 < u j then 1 else 0) := by
    simpa using inclusion (0 < u i) (0 < u j)
  have hp (u : V5) : planeRow A i j u =
      2 * (if u i = 0 ∧ u j = 0 then (1:ℤ) else 0) -
        (if addLetter u i ∉ A.T ∧ addLetter u j ∉ A.T then 1 else 0) := by
    simp only [planeRow,mem_miss]
    split <;> simp
  have hi := reindex A i (fun _ => (1:ℤ))
  have hj := reindex A j (fun _ => (1:ℤ))
  have hab := reindex_pair A hne
  have hn : (0:ℤ) ≤ ∑ u ∈ A.T, planeRow A i j u := by
    simp only [he,h0,sum_sub_distrib,sum_add_distrib] at hc
    simp only [hp,h0,inclusion (addLetter _ i ∈ A.T) (addLetter _ j ∈ A.T),
      sum_sub_distrib,sum_add_distrib,← mul_sum]
    linarith only [hi,hj,hab,hc]
  have ho : planeRow A i j 0 = 2 := by simp [planeRow]
  rw [← sum_erase_add _ _ A.zero,ho] at hn
  unfold pts
  omega

end Wilf.Six
