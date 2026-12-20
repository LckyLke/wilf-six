module

public import Wilf.Six.Charge.Edges

/-! The terms not accounted for by directed edges. Face coefficients
are signed. All other coefficients multiply one-sided inequalities. -/

@[expose] public section
open Finset
namespace Wilf.Six.Charge
open NumSgp R29

inductive Term where
  | face (X : Letters) (w : ℤ)
  | rank (I : Letters) (a w : ℕ)
  | plane (i j : Dir) (w : ℕ)
  | rise (q j w : ℕ)
  | short (w : ℕ)

namespace Term

def charge (J b : ℕ) (D : Data5) : Term → ℤ
  | .face X w => if D.X = X ∧ D.length = X.card then w else 0
  | .rank I a w =>
      let N := I ∩ D.absent
      w * ((min (a+1) N.card : ℕ) -
        (↑(if N.card < a+1 then (I \ D.X).card else
          if N.card = a+1 then (N \ D.X).card else 0) : ℤ))
  | .plane i j w => if i = j then 0 else
      w * ((if i ∉ D.X ∧ j ∉ D.X then 2 else 0) -
        (if i ∈ D.absent ∧ j ∈ D.absent then 1 else 0) : ℤ)
  | .rise q j w => if q = 0 ∨ J < j+1 then 0 else
      w * ((if D.length = q+1 ∧ j ≤ D.height then (D.X.card : ℤ) else 0) -
        (if D.length = q ∧ j+1 ≤ D.height then 1 else 0))
  | .short w => if b ≤ 56 ∧ D.length ≤ 3 then -(w : ℤ) else 0

def lower (F : Family) (b : ℕ) : Term → ℤ
  | .face X w => if X ∈ F then w else 0
  | .rank I _ w => (w : ℤ) * I.card
  | .plane i j w => if i = j then 0 else (w : ℤ) * (-2)
  | .rise .. => 0
  | .short w => if b ≤ 56 then -(w : ℤ) * 47 else 0

variable {A : Stair5} {S : NumSgp} {σ : Dir ≃ S.Gen}

theorem face_eq (A : Stair5) (J : ℕ) (e : Relabel) (X : Letters) (w : ℤ) :
    (∑ u ∈ pts A, if (atWord A J e u).X = X ∧ len u = X.card then w else 0) =
      if X ∈ renameFamily e (faces A) then w else 0 := by
  let Y := renameSet e.symm X
  have he : renameSet e Y = X := by ext; simp [Y,renameSet,mem_map_equiv]
  rw [← he]
  simp only [rename_face]
  simp only [word_X,rename_card,(rename_inj e).eq_iff]
  by_cases hy : Y ∈ faces A
  · obtain ⟨hn,hm⟩ := mem_faces.mp hy
    have hh := congrArg (w * ·) (face_count A Y hn hm)
    simpa only [hy,↓reduceIte,mul_sum,mul_ite,mul_one,mul_zero] using hh
  · rw [ite_eq_right hy]
    refine sum_eq_zero fun u hu => ite_eq_right fun h => hy ?_
    exact mem_image.mpr ⟨u,hu,h.1⟩

theorem rise_bound (A : Stair5) (J q j : ℕ) (hq : 0 < q) (hj : j+1 ≤ J) :
    0 ≤ ∑ u ∈ pts A,
      ((if len u = q+1 ∧ j ≤ min J (A.ht u) then (suppSize u : ℤ) else 0) -
        (if len u = q ∧ j+1 ≤ min J (A.ht u) then 1 else 0)) := by
  rw [nz_sum (by simp [Ne.symm hq.ne']),sum_sub_distrib,sub_nonneg]
  have hh := Wilf.Six.rise A q j
  rw [card_filter,sum_filter] at hh
  have h := Int.ofNat_le.mpr hh
  simpa only [le_min_iff,hj,show j ≤ J by omega,true_and, Nat.cast_sum,Nat.cast_ite,
    Nat.cast_zero,Nat.cast_one] using h

theorem short_bound (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (hm : S.mult ≤ 56) (w : ℕ) :
    -(w : ℤ) * 47 ≤ ∑ u ∈ pts A, if len u ≤ 3 then -(w : ℤ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonpos_right (by exact_mod_cast short_row hA hm) (by simp)

theorem bound (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (J b : ℕ) (hm : S.mult ≤ b) (e : Relabel) (t : Term) :
    lower (renameFamily e (faces A)) b t ≤
      ∑ u ∈ pts A, charge J b (atWord A J e u) t := by
  cases t with
  | face X w => exact (face_eq A J e X w).symm.le
  | rank I a w =>
    let Y := renameSet e.symm I
    have he : renameSet e Y = I := by ext; simp [Y,renameSet,mem_map_equiv]
    rw [← he]
    have h := mul_le_mul_of_nonneg_left (rank_subset_bound hA Y (a+1) (by omega))
      (Int.natCast_nonneg w)
    rw [mul_sum] at h
    simpa only [charge,lower,word_X,word_absent,renameSet,← map_inter,← Finset.map_sdiff,
      card_map,rankRow] using h
  | plane i j w =>
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b',rfl⟩ := e.surjective j
    by_cases h : a = b'
    · simp [charge,lower,h]
    have hh := mul_le_mul_of_nonneg_left (plane_bound (stairN_tile hA) h)
      (Int.natCast_nonneg w)
    rw [mul_sum] at hh
    simpa [lower,charge,e.injective.eq_iff,h,planeRow] using hh
  | rise q j w =>
    by_cases hh : q = 0 ∨ J < j+1
    · simp only [charge,lower,hh,↓reduceIte,sum_const_zero,le_refl]
    have hv := mul_le_mul_of_nonneg_left (rise_bound A J q j (by omega) (by omega))
      (Int.natCast_nonneg w)
    rw [mul_sum] at hv
    simp only [charge,lower,hh,↓reduceIte,word_len,word_X,rename_card,word_height,mul_zero,size_supp] at hv ⊢
    exact hv
  | short w =>
    by_cases hh : b ≤ 56
    · simpa [charge,lower,hh] using short_bound hA (hm.trans hh) w
    · simp [charge,lower,hh]

def total (J b : ℕ) (L : List Term) (D : Data5) := (L.map (charge J b D)).sum
def floorSum (F : Family) (b : ℕ) (L : List Term) := (L.map (lower F b)).sum

theorem total_bound (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (J b : ℕ) (hm : S.mult ≤ b) (e : Relabel) (L : List Term) :
    floorSum (renameFamily e (faces A)) b L ≤
      ∑ u ∈ pts A, total J b L (atWord A J e u) := by
  induction L with
  | nil => simp [floorSum,total]
  | cons t ts ih =>
    simp only [floorSum,total,List.map_cons,List.sum_cons,sum_add_distrib]
    exact add_le_add (bound hA J b hm e t) ih

end Term
end Wilf.Six.Charge
