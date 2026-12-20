module

public import Wilf.Six.Charge.Scan

/-!
Parallel comparison of signed margins. The mathematical value being
packed is a linear combination of vectors. Only the final vector
requires a magnitude bound. Adding a constant bias makes its digits
nonnegative, so a single bit mask tests any chosen subset of them.
-/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Lanes

def word (n : ℕ) (g : ℕ → ℤ) := ∑ i ∈ range n, (2:ℤ)^(96*i) * g i
def magnitude : ℤ := 2^95
def bounded (n : ℕ) (g : ℕ → ℤ) :=
  ∀ i < n, -magnitude ≤ g i ∧ g i < magnitude
def offset (n : ℕ) := word n (fun _ => magnitude)
def accepts (n mask : ℕ) (v : ℤ) : Bool :=
  ((v + offset n).toNat &&& mask) == mask

theorem word_add (n : ℕ) (g f : ℕ → ℤ) :
    word n (fun i => g i + f i) = word n g + word n f := by
  simp only [word,mul_add,sum_add_distrib]

theorem word_sub (n : ℕ) (g f : ℕ → ℤ) :
    word n (fun i => g i - f i) = word n g - word n f := by
  simp only [word,mul_sub,sum_sub_distrib]

theorem word_mul (n : ℕ) (g : ℕ → ℤ) (c : ℤ) :
    word n (fun i => c * g i) = c * word n g := by
  simp only [word,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem word_cons (n : ℕ) (g : ℕ → ℤ) :
    word (n+1) g = g 0 + 2^96 * word n (fun i => g (i+1)) := by
  rw [word,word,sum_range_succ',mul_sum]
  simp only [mul_zero,pow_zero,one_mul]
  rw [add_comm _ (g 0)]
  refine congrArg (g 0 + ·) ?_
  apply sum_congr rfl
  intro i _
  rw [Nat.mul_add,Nat.mul_one,pow_add]
  ring

theorem word_pos {n : ℕ} {g : ℕ → ℤ} (h : ∀ i < n, 0 ≤ g i) : 0 ≤ word n g :=
  sum_nonneg fun i hi => mul_nonneg (by positivity) (h i (mem_range.mp hi))

theorem digit {n : ℕ} {g : ℕ → ℤ} (h : ∀ i < n, 0 ≤ g i ∧ g i < 2^96)
    {i : ℕ} (hi : i < n) :
    (word n g).toNat.testBit (95+96*i) = (g i).toNat.testBit 95 := by
  induction n generalizing i g with
  | zero => omega
  | succ n ih =>
    let t := fun j => g (j+1)
    have ht (j) (hj : j < n) : 0 ≤ t j ∧ t j < 2^96 := h _ (by omega)
    have hv := word_pos (fun j hj => (ht j hj).1)
    have hx := h 0 (Nat.zero_lt_succ n)
    have he : (word (n+1) g).toNat = (g 0).toNat + 2^96 * (word n t).toNat := by
      rw [word_cons]
      change (g 0 + 2^96 * word n t).toNat = _
      norm_num at hx ⊢
      omega
    rw [he]
    cases i with
    | zero =>
      have hm : ((g 0).toNat + 2^96 * (word n t).toNat) % 2^96 = (g 0).toNat := by
        norm_num at hx ⊢
        omega
      have hh := congrArg (fun z : ℕ => z.testBit 95) hm
      simpa only [Nat.testBit_mod_two_pow,show decide (95 < 96) = true by decide,
        Bool.true_and,Nat.mul_zero,Nat.add_zero] using hh
    | succ i =>
      have hd : ((g 0).toNat + 2^96 * (word n t).toNat) / 2^96 = (word n t).toNat := by
        norm_num at hx ⊢
        omega
      rw [show 95+96*(i+1) = 95+96*i+96 by omega,← Nat.testBit_div_two_pow,hd]
      exact ih ht (by omega : i < n)

theorem sound {n mask : ℕ} {g : ℕ → ℤ} {v : ℤ}
    (hv : v = word n g) (hb : bounded n g) (hc : accepts n mask v = true)
    {i : ℕ} (hi : i < n) (hm : mask.testBit (95+96*i) = true) : 0 ≤ g i := by
  have hh (j) (hj : j < n) : 0 ≤ g j + magnitude ∧ g j + magnitude < 2^96 := by
    have := hb j hj
    norm_num [magnitude] at this ⊢
    omega
  rw [accepts,hv,offset,← word_add,beq_iff_eq] at hc
  have h := congrArg (fun z => Nat.testBit z (95+96*i)) hc
  simp only [Nat.testBit_and,hm,Bool.and_true,digit hh hi] at h
  by_contra! hn
  have hl : (g i + magnitude).toNat < 2^95 := by
    norm_num [magnitude]
    omega
  rw [Nat.testBit_lt_two_pow hl] at h
  contradiction

theorem offset_mul (n : ℕ) :
    (2^96-1) * offset n = magnitude * ((2:ℤ)^(96*n)-1) := by
  induction n with
  | zero => simp [offset,word]
  | succ n ih =>
    have he : offset (n+1) = magnitude + 2^96 * offset n := word_cons _ _
    rw [he,Nat.mul_add,Nat.mul_one,pow_add]
    linear_combination 2^96 * ih

def signs (n : ℕ) : ℕ :=
  (2^95 * (2^(96*n)-1)) / (2^96-1)

theorem signs_eq (n : ℕ) : (signs n : ℤ) = offset n := by
  have hh : 0 ≤ offset n := word_pos (fun _ _ => by norm_num [magnitude])
  have ht : 2^95 * (2^(96*n)-1) = (2^96-1)* (offset n).toNat := by
    zify [show 1 ≤ (2:ℕ)^(96*n) by exact Nat.one_le_pow _ _ (by decide),
      show 1 ≤ (2:ℕ)^96 by decide]
    rw [Int.toNat_of_nonneg hh]
    exact (offset_mul n).symm
  rw [signs,ht,Nat.mul_div_cancel_left _ (by decide : 0 < 2^96-1),Int.toNat_of_nonneg hh]

theorem signs_bit {n i : ℕ} (hi : i < n) :
    (signs n).testBit (95+96*i) = true := by
  have hh := digit (g := fun _ => magnitude) (fun _ _ => by norm_num [magnitude]) hi
  change (offset n).toNat.testBit _ = _ at hh
  rw [← signs_eq,Int.toNat_natCast] at hh
  exact hh.trans (by decide +kernel)

def nonnegative (n : ℕ) (v : ℤ) : Bool :=
  ((v + signs n).toNat &&& signs n) == signs n

theorem nonnegative_ok {n : ℕ} {g : ℕ → ℤ} {v : ℤ}
    (hv : v = word n g) (hb : bounded n g) (hc : nonnegative n v = true)
    {i : ℕ} (hi : i < n) : 0 ≤ g i := by
  rw [nonnegative,signs_eq] at hc
  exact sound hv hb hc hi (signs_bit hi)

end Wilf.Six.Charge.Lanes
