module

public import Wilf.Six.Reduction

/-! Generating-set version of the established ranges. -/

@[expose] public section

namespace Wilf

open Classical in
/-- The coefficient is the actual size of the generating set. The multiplicity
    is the least positive element of its closure. -/
theorem wilf_six_range_plain (A : Finset ℕ) (hA : A.card ≤ 6)
    (hfin : ((AddSubmonoid.closure (A : Set ℕ) : Set ℕ)ᶜ).Finite) (c : ℕ)
    (hc : IsLeast {c : ℕ | ∀ n, c ≤ n → n ∈ AddSubmonoid.closure (A : Set ℕ)} c)
    (m : ℕ) (hm : IsLeast {n : ℕ | 0 < n ∧ n ∈ AddSubmonoid.closure (A : Set ℕ)} m)
    (hr : A.card ≤ 5 ∨ m ≤ 18 ∨ 305 ≤ m ∨ c ≤ 2*m) :
    c ≤ A.card * ((Finset.range c).filter fun x => x ∈ AddSubmonoid.closure (A : Set ℕ)).card := by
  let S : NumSgp := ⟨AddSubmonoid.closure (A : Set ℕ), hfin⟩
  have hcond : S.cond = c :=
    le_antisymm (S.cond_le hc.1) (hc.2 fun _ hn => S.mem_of_cond_le hn)
  have hmult : S.mult = m :=
    le_antisymm (NumSgp.mult_le hm.1.2 hm.1.1.ne') (hm.2 ⟨S.mult_pos,S.mult_mem⟩)
  have hsub : S.prims ⊆ A := fun _ hp =>
    S.prims_subset_of_closure (A := (A : Set ℕ)) rfl (S.mem_prims.mp hp)
  have he : S.embDim ≤ A.card := Finset.card_le_card hsub
  have hw : S.cond ≤ S.embDim * S.left.card := by
    by_cases h : S.embDim ≤ 5
    · exact S.wilf_le_five h
    have h6 : S.embDim = 6 := by omega
    rcases hr with h5 | hl | hh | hs
    · omega
    · exact S.wilf_six_small h6 (by omega)
    · exact S.wilf_six_large h6 (by omega)
    · exact S.wilf_of_cond_le_two_mult (by omega)
  have b := hw.trans (Nat.mul_le_mul_right _ he)
  rw [NumSgp.left,hcond] at b
  exact b

end Wilf
