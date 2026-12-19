module

public import Wilf.Six.Sumset.Sound
public import Wilf.Six.Sumset.Range41
public import Wilf.Six.Sumset.Range47
public import Wilf.Six.Sumset.Range51
public import Wilf.Six.Sumset.Range54

/-! The finite sumset calculation and its applications to canonical words. -/

@[expose] public section
open Finset
namespace Wilf.Six
open R29 NumSgp

theorem short_check : ShortCheck := by
  intro m hl hu
  apply Sumset.scan_sound m hl hu
  interval_cases m
  · exact Sumset.m41
  · exact Sumset.m42
  · exact Sumset.m43
  · exact Sumset.m44
  · exact Sumset.m45
  · exact Sumset.m46
  · exact Sumset.m47
  · exact Sumset.m48
  · exact Sumset.m49
  · exact Sumset.m50
  · exact Sumset.m51
  · exact Sumset.m52
  · exact Sumset.m53
  · exact Sumset.m54
  · exact Sumset.m55
  · exact Sumset.m56

theorem short_exclusion : ShortExclusion := short_check.exclude

variable {A : Stair5} {S : NumSgp} {σ : Dir ≃ S.Gen}

theorem short_row (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u)) (hu : S.mult ≤ 56) :
    #((pts A).filter (fun u => len u ≤ 3)) ≤ 47 :=
  short_check.row hA hu

theorem long_word (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u)) (hm : 41 ≤ S.mult) :
    ∃ u ∈ A.T, 4 ≤ len u := by
  by_contra! h
  exact short_exclusion S σ A hA hm (fun u hu => Nat.le_of_lt_succ (h u hu))

theorem light_exists (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u)) (hm : 41 ≤ S.mult) :
    (small σ 3).Nonempty := by
  obtain ⟨u,hu,hl⟩ := long_word hA hm
  by_contra h
  have hb := leastBig_le σ 3 u
  rw [not_nonempty_iff_eq_empty.mp h] at hb
  simp only [sdiff_empty,leastBig,subset_univ,↓reduceIte] at hb
  have := heavy_bound hA (by decide : 0 < 3) hu (by omega)
  omega

/-- Only the two interval tables are required after the sumset calculation. -/
theorem six_of_tables (h₃ : Table 3 22 163) (h₄ : Table 4 57 304) :
    StatementCheck.Plain 6 :=
  plain_of_tables short_exclusion h₃ h₄

end Wilf.Six

namespace Wilf.NumSgp
open Six R29

/-- An Apéry set of size at least 41 in embedding dimension six
    contains a word with at least four letters. -/
theorem conductor_six (S : NumSgp) (he : S.embDim = 6) (hm : 41 ≤ S.mult) :
    3*S.mult + 5 ≤ S.cond := by
  obtain ⟨σ⟩ := exists_equiv (n := 5) he
  obtain ⟨A,hA,_⟩ := exists_stairN σ
  obtain ⟨u,hu,hl⟩ := long_word hA hm
  have hw : len u * (S.mult+1) ≤ StairN.wt (fun i => (σ i).val) u := by
    rw [len,sum_mul]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (stairN_wt_gt σ i)
  have := (Nat.mul_le_mul_right (S.mult+1) hl).trans (hw.trans (stairN_wt_le hA hu))
  omega

end Wilf.NumSgp
