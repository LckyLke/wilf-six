module

public import Wilf.Six.Short
public import Wilf.Six.Sumset.Digits

/-!
Cubing the packed polynomial of the six residues counts ordered
triples. Reduction modulo 512^m - 1 wraps exponents modulo m.
-/

@[expose] public section
open Finset
namespace Wilf.Six.Sumset

abbrev Index := Fin 6 × Fin 6 × Fin 6

variable {m : ℕ} [NeZero m]

def total (f : Fin 6 → ZMod m) (t : Index) := f t.1 + f t.2.1 + f t.2.2

def coefficients (f : Fin 6 → ZMod m) (r : ℕ) :=
  #(univ.filter (fun t : Index => (total f t).val = r))

def polynomial (f : Fin 6 → ZMod m) := ∑ i, 512^(f i).val

omit [NeZero m] in
theorem coeff_le (f : Fin 6 → ZMod m) (r : ℕ) : coefficients f r ≤ 216 := by
  refine (card_filter_le _ _).trans ?_
  simp [Index]

theorem coeff_support (f : Fin 6 → ZMod m) :
    (range m).filter (fun i => 0 < coefficients f i) = (tripleSums f).image ZMod.val := by
  ext i
  rw [mem_filter,mem_image]
  constructor
  · intro h
    obtain ⟨t,ht⟩ := card_pos.mp h.2
    exact ⟨total f t,mem_tripleSums f _ _ _,(mem_filter.mp ht).2⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨mem_range.mpr x.val_lt,card_pos.mpr ?_⟩
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact ⟨t,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem pack_coeff (f : Fin 6 → ZMod m) :
    pack m (coefficients f) = ∑ t : Index, 512^(total f t).val := by
  simp only [pack,coefficients,card_filter,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => by simp [(total f t).val_lt]

theorem pow_wrap (m a : ℕ) : 512^a ≡ 512^(a%m) [MOD 512^m-1] := by
  have hh : 512^m ≡ 1 [MOD 512^m-1] := by
    have hp : 0 < 512^m := by positivity
    have h : (512^m-1) + 1 ≡ 1 [MOD 512^m-1] := by simp [Nat.ModEq]
    rwa [Nat.sub_add_cancel hp] at h
  have he := (hh.pow (a/m)).mul_left (512^(a%m))
  rwa [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,mul_one] at he

theorem cube_mod (f : Fin 6 → ZMod m) :
    (polynomial f)^3 ≡ pack m (coefficients f) [MOD 512^m-1] := by
  rw [pack_coeff]
  have h : (polynomial f)^3 =
      ∑ t : Index, 512^((f t.1).val + (f t.2.1).val + (f t.2.2).val) := by
    simp only [Index,Fintype.sum_prod_type,pow_add,polynomial,pow_succ,pow_zero,one_mul,
      sum_mul,mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ac_rfl
  rw [h]
  apply Nat.ModEq.sum
  intro t _
  have he : total f t = (((f t.1).val + (f t.2.1).val + (f t.2.2).val : ℕ) : ZMod m) := by
    simp [total]
  rw [he,ZMod.val_natCast]
  exact pow_wrap _ _

theorem count_eq (hm : m ≤ 56) (f : Fin 6 → ZMod m) :
    countS m (polynomial f) = #(tripleSums f) := by
  rw [count_pack (NeZero.pos m) hm (coefficients f) (coeff_le f) (cube_mod f),
    coeff_support,card_image_of_injective _ (ZMod.val_injective m)]

end Wilf.Six.Sumset
