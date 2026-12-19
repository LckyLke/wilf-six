module

public import Wilf.Six.Plane
public import Wilf.Six.Face
public import Wilf.Six.Graph

/-!
Directed edges with their actual letter and support. Summing the
exponent before adding the letter gives all the old-letter rows.
Height cuts can be applied before reindexing at the target.
-/

@[expose] public section
open Finset
namespace Wilf.Six
open R29

variable {A : Stair5} {u : V5} {i : Dir}

theorem miss_increases (A : Stair5) (u : V5) (i : Dir) :
    miss A u ⊆ miss A (addLetter u i) := by
  intro j hj
  refine mem_miss.mpr fun hv => (mem_miss.mp hj) (A.down hv ?_)
  rw [commute]
  exact before _ _

theorem supp_add (u : V5) (i : Dir) : supp (addLetter u i) = insert i (supp u) :=
  supp_update _ _ _ (by omega)

theorem face_word (u : V5) (h : len u = suppSize u) : u = indicator (supp u) := by
  have he : indicator (supp u) ≤ u := by
    intro i
    simp only [indicator,mem_supp]
    split <;> omega
  by_contra hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hl : len (indicator (supp u)) < len u :=
    sum_lt_sum (fun j _ => he j) ⟨i,mem_univ i,lt_of_le_of_ne (he i) (Ne.symm hi)⟩
  rw [indicator_len,size_supp] at hl
  omega

theorem face_count (A : Stair5) (Z : Finset Dir) (hZ : Z.Nonempty)
    (hz : indicator Z ∈ A.T) :
    (∑ u ∈ pts A, if supp u = Z ∧ len u = Z.card then (1:ℤ) else 0) = 1 := by
  have hs : (pts A).filter (fun u => supp u = Z ∧ len u = Z.card) = {indicator Z} := by
    ext u
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨_,he,hl⟩
      have hh : len u = suppSize u := by rw [← size_supp,he,hl]
      exact (face_word u hh).trans (congrArg indicator he)
    · rintro rfl
      refine ⟨mem_erase.mpr ⟨?_,hz⟩,indicator_supp Z,indicator_len Z⟩
      intro he
      have := indicator_len Z
      rw [he,len_zero] at this
      have := card_pos.mpr hZ
      omega
  rw [← sum_filter,hs,sum_singleton]

def source (A : Stair5) (Z : Finset Dir) (q : ℕ) (i : Dir) (u : V5) : Prop :=
  addLetter u i ∈ A.T ∧ insert i (supp u) = Z ∧ len u = q

def dest (Z : Finset Dir) (q : ℕ) (v : V5) : Prop :=
  supp v = Z ∧ len v = q+1

instance (A : Stair5) (Z : Finset Dir) (q : ℕ) (i : Dir) (u : V5) :
    Decidable (source A Z q i u) := by unfold source; infer_instance

instance (Z : Finset Dir) (q : ℕ) (v : V5) : Decidable (dest Z q v) := by
  unfold dest
  infer_instance

theorem label_edge (A : Stair5) {Z : Finset Dir} (hi : i ∈ Z) {q : ℕ} (hq : 0 < q)
    (f : V5 → ℤ) :
    (∑ u ∈ pts A, if source A Z q i u then f (addLetter u i) else 0) =
      ∑ v ∈ pts A, if dest Z q v then f v else 0 := by
  rw [nz_sum (by simp [source,hq.ne]),nz_sum (by simp [dest])]
  have h := reindex A i (fun v => if dest Z q v then f v else 0)
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun u _ => ?_
    simp only [source,dest,len_add,supp_add,Nat.add_right_cancel_iff]
    split_ifs <;> first | rfl | tauto
  · refine sum_congr rfl fun v _ => ?_
    have hh : dest Z q v → 0 < v i := fun hv => mem_supp.mp (hv.1.symm ▸ hi)
    split_ifs <;> first | rfl | tauto

theorem label_cut (A : Stair5) {Z : Finset Dir} (hi : i ∈ Z) {q : ℕ} (hq : 0 < q)
    (P Q : V5 → Prop) [DecidablePred P] [DecidablePred Q]
    (step : ∀ u, addLetter u i ∈ A.T → Q (addLetter u i) → P u) :
    (∑ v ∈ pts A, if dest Z q v ∧ Q v then (1:ℤ) else 0) ≤
      ∑ u ∈ pts A, if source A Z q i u ∧ P u then 1 else 0 := by
  have h := label_edge A hi hq (fun v => if Q v then 1 else 0)
  refine le_trans (le_of_eq (Eq.trans ?_ h.symm)) ?_
  · refine sum_congr rfl fun v _ => ?_
    split_ifs <;> first | rfl | tauto
  · refine sum_le_sum fun u _ => ?_
    by_cases hu : source A Z q i u
    · have hq' := step _ hu.1
      by_cases hh : Q (addLetter u i)
      · simp [hu,hh,hq' hh]
      · simp [hu,hh]; split <;> norm_num
    · simp [hu]

theorem label_height (A : Stair5) {Z : Finset Dir} (hi : i ∈ Z) {q : ℕ} (hq : 0 < q)
    (j : ℕ) :
    (∑ v ∈ pts A, if dest Z q v ∧ j ≤ A.ht v then (1:ℤ) else 0) ≤
      ∑ u ∈ pts A, if source A Z q i u ∧ j+1 ≤ A.ht u then 1 else 0 :=
  label_cut A hi hq _ _ fun _ hv hh => (show j ≤ _ from hh).trans_lt (ht_step A hv)

theorem label_missing (A : Stair5) {Z : Finset Dir} (hi : i ∈ Z) {q : ℕ} (hq : 0 < q)
    (a : ℕ) :
    (∑ v ∈ pts A, if dest Z q v ∧ #(miss A v) ≤ a then (1:ℤ) else 0) ≤
      ∑ u ∈ pts A, if source A Z q i u ∧ #(miss A u) ≤ a then 1 else 0 :=
  label_cut A hi hq _ _ fun u _ hh => (card_le_card (miss_increases A u i)).trans hh

end Wilf.Six
