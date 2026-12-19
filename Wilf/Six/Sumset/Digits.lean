module

public import Mathlib
public import Wilf.Six.Sumset.Scan

/-! The radix computation in the finite scan counts nonzero coefficients.
Every operation in this file is on unbounded natural numbers. -/

@[expose] public section
open Finset
namespace Wilf.Six.Sumset

def pack (m : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range m, 512^i * f i

def ones (m : ℕ) := (512^m-1) / 511

def flag (x : ℕ) : ℕ := if 0 < x then 1 else 0

theorem ones_mul (m : ℕ) : 511 * ones m = 512^m-1 := by
  apply Nat.mul_div_cancel'
  simpa using Nat.sub_dvd_pow_sub_pow 512 1 m

theorem ones_succ (m : ℕ) : ones (m+1) = 1 + 512 * ones m := by
  have hh := ones_mul (m+1)
  rw [pow_succ] at hh
  have h0 := ones_mul m
  have hp : 0 < 512^m := by positivity
  omega

theorem pack_succ (m : ℕ) (f : ℕ → ℕ) :
    pack (m+1) f = f 0 + 512 * pack m (fun i => f (i+1)) := by
  rw [pack,sum_range_succ',pack,mul_sum,add_comm]
  simp only [pow_zero,one_mul,pow_succ',mul_assoc]

theorem pack_bound {m : ℕ} (hm : 0 < m) (f : ℕ → ℕ)
    (hf : ∀ i, f i ≤ 216) : pack m f < 512^m-1 := by
  have ha : pack m f ≤ 216 * pack m (fun _ => 1) := by
    rw [pack,pack,mul_sum]
    exact sum_le_sum fun i _ => by simpa [mul_comm] using Nat.mul_le_mul_left (512^i) (hf i)
  have he : pack m (fun _ => 1) = ones m := by
    clear ha hm
    induction m with
    | zero => rfl
    | succ n ih =>
      rw [pack_succ,ones_succ,ih]
  have hn : 0 < ones m := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [ones_succ]
    omega
  rw [he] at ha
  have := ones_mul m
  omega

theorem digit_and {x : ℕ} (hx : x ≤ 216) :
    (x+255) &&& 256 = 256 * flag x := by
  have h1 : ((x+255) &&& 256) % 256 = 0 := by
    rw [show (256:ℕ) = 2^8 by rfl,Nat.and_mod_two_pow]
    simp
  have h2 : ((x+255) &&& 256) / 256 = flag x := by
    rw [show (256:ℕ) = 2^8 by rfl,Nat.and_div_two_pow]
    norm_num [flag]
    split <;> omega
  omega

theorem and_step {x y : ℕ} (hx : x < 512) (hy : y < 512) (a b : ℕ) :
    (x + 512*a) &&& (y + 512*b) = (x &&& y) + 512*(a &&& b) := by
  have h1 : ((x + 512*a) &&& (y + 512*b)) % 512 = x &&& y := by
    rw [show (512:ℕ) = 2^9 by rfl,Nat.and_mod_two_pow]
    norm_num [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  have h2 : ((x + 512*a) &&& (y + 512*b)) / 512 = a &&& b := by
    rw [show (512:ℕ) = 2^9 by rfl,Nat.and_div_two_pow]
    norm_num [Nat.add_mul_div_left,Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy]
  omega

theorem flag_pack (m : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 216) :
    (pack m f + 255 * ones m) &&& (256 * ones m) = 256 * pack m (fun i => flag (f i)) := by
  induction m generalizing f with
  | zero => simp [pack,ones]
  | succ n ih =>
    rw [pack_succ,ones_succ,pack_succ]
    have h := ih (fun i => f (i+1)) (fun i => hf (i+1))
    have ha := hf 0
    rw [show f 0 + 512 * pack n (fun i => f (i+1)) + 255 * (1 + 512 * ones n) =
          f 0 + 255 + 512*(pack n (fun i => f (i+1)) + 255 * ones n) by ring,
        show 256 * (1 + 512 * ones n) = 256 + 512*(256 * ones n) by ring,
        and_step (by omega) (by decide),digit_and ha,h]
    ring

theorem count_pack {m p : ℕ} (hm : 0 < m) (hm' : m ≤ 56)
    (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 216)
    (hp : p^3 ≡ pack m f [MOD 512^m-1]) :
    countS m p = #((range m).filter (fun i => 0 < f i)) := by
  have he : p^3 % (512^m-1) = pack m f := Eq.trans hp (Nat.mod_eq_of_lt (pack_bound hm f hf))
  unfold countS
  dsimp only
  rw [he]
  change ((pack m f + 255 * ones m) &&& (256 * ones m)) / 256 % 511 = _
  rw [flag_pack m f hf,Nat.mul_div_cancel_left _ (by decide)]
  have hc : #((range m).filter (fun i => 0 < f i)) < 511 :=
    lt_of_le_of_lt (card_filter_le _ _) (by rw [card_range]; omega)
  rw [← Nat.mod_eq_of_lt hc,card_filter]
  apply Nat.ModEq.sum
  intro i _
  have hx : 512 ≡ 1 [MOD 511] := by decide
  simpa only [one_pow,one_mul,flag] using (hx.pow i).mul_right (flag (f i))

end Wilf.Six.Sumset
