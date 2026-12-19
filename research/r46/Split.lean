module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
namespace Wilf.R46

/-- If every letter in a nonempty word has weight at most (c-1)/p,
the sum of the letter bounds gives p*w ≤ l*(c-1). -/
theorem cheap_sum {α : Type*} (I : Finset α) (a : α → ℤ) (p c : ℤ)
    (h : ∀ i ∈ I, p*a i ≤ c-1) :
    p*(∑ i ∈ I, a i) ≤ (I.card : ℤ)*(c-1) := by
  rw [mul_sum]
  simpa only [sum_const, nsmul_eq_mul] using (sum_le_sum h)

/-- The extra contribution from words supported on small letters.
The hypothesis on c follows from the existence of a small letter. -/
theorem cheap_count (p l w m c L : ℤ)
    (hp : 0 < p) (hm : 0 < m) (hc : p*m ≤ c-1)
    (hl : l ≤ p) (hw : p*w ≤ l*(c-1)) (hL : c ≤ w+m*L) :
    p+1-l ≤ L := by
  have h₁ := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hl)
  have h₂ : w+(p-l)*m ≤ c-1 := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  by_contra! h
  have h₃ : L ≤ p-l := by omega
  linarith [mul_le_mul_of_nonneg_left h₃ hm.le]

/-- At least p large occurrences plus any extra letter are impossible.
Here B is the sum of the selected p weights and v the rest. -/
theorem large_exclusion (p B v c m : ℤ)
    (hp : 0 < p) (hB : p*(c-1) < p*B)
    (hv : m ≤ v) (hw : B+v ≤ c+m-1) : False := by
  have h : B ≤ c-1 := by linarith
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left h hp.le)) hB

/-- The selected p large occurrences have weight greater than c-1. -/
theorem large_sum {α : Type*} (I : Finset α) (a : α → ℤ) (p c : ℤ)
    (hne : I.Nonempty) (hp : (I.card : ℤ) = p)
    (h : ∀ i ∈ I, c-1 < p*a i) :
    p*(c-1) < p*(∑ i ∈ I, a i) := by
  have H := sum_lt_sum_of_nonempty hne h
  rw [sum_const, nsmul_eq_mul, hp, ← mul_sum] at H
  exact H

/-- Fix one incoming direction. Deletion is injective, and every
target that passes a height and missing-direction cut has a predecessor
passing the source cut. -/
theorem directional {α β : Type*} (Z : Finset α) (Y : Finset β)
    (del : α → β) (hdel : Set.InjOn del ↑Z) (hmap : ∀ z ∈ Z, del z ∈ Y)
    (HZ KZ : α → ℕ) (HY KY : β → ℕ) (j a : ℕ)
    (hh : ∀ z ∈ Z, HZ z + 1 ≤ HY (del z))
    (hk : ∀ z ∈ Z, KY (del z) ≤ KZ z) :
    (Z.filter fun z => j ≤ HZ z ∧ KZ z ≤ a).card ≤
      (Y.filter fun y => j+1 ≤ HY y ∧ KY y ≤ a).card := by
  apply card_le_card_of_injOn del
  · intro z hz
    obtain ⟨hz', hj, ha⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hmap z hz', (Nat.add_le_add_right hj 1).trans (hh z hz'),
      (hk z hz').trans ha⟩
  · exact hdel.mono (show ↑(Z.filter _) ⊆ (↑Z : Set α) from
      fun _ hz => (mem_filter.mp hz).1)

/-- Integer endpoint test with the total price before isolating the
coefficient of m. The outer bound is the tangent estimate for n=5. -/
theorem certificate (W m U S price z R lo hi : ℤ)
    (hm : lo ≤ m) (hm' : m ≤ hi)
    (hlo : z-U^2-R < (z-4*U^2-S)*lo)
    (hhi : z-U^2-R < (z-4*U^2-S)*hi)
    (hs : z*(m-1)+R ≤ price)
    (hw : U^2-4*m*U^2-m*S+price ≤ 2*U^2*(W+1)) :
    0 ≤ W := by
  have hg : z-U^2-R < (z-4*U^2-S)*m := by
    rcases le_total 0 (z-4*U^2-S) with h | h
    · exact hlo.trans_le (mul_le_mul_of_nonneg_left hm h)
    · exact hhi.trans_le (mul_le_mul_of_nonpos_left hm' h)
  by_contra! h
  have hw' : W+1 ≤ 0 := by omega
  linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*U^2 by positivity) hw']

end Wilf.R46

#print axioms Wilf.R46.cheap_sum
#print axioms Wilf.R46.cheap_count
#print axioms Wilf.R46.large_exclusion
#print axioms Wilf.R46.large_sum
#print axioms Wilf.R46.directional
#print axioms Wilf.R46.certificate
