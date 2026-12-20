module

public import Wilf.Six.Charge.Magnitude

/-!
Pack 17 possible excess lengths and 6 heights in one integer. The grid
is linear even for signed functions. A bound on the final margin justifies
reading sign bits. None of the intermediate integers need to be bounded.
-/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Grid
open Lanes

abbrev Fn := ℕ → ℕ → ℤ

def col (f : ℕ → ℤ) := word 6 f
def row (f : ℕ → ℤ) := ∑ y ∈ range 17, (2:ℤ)^(576*y) * f y
def pack (g : Fn) := row fun y => col (g y)

theorem as_word (g : Fn) :
    pack g = word 102 (fun i => g (i/6) (i%6)) := by
  suffices hh : ∀ n : ℕ, (∑ y ∈ range n, (2:ℤ)^(576*y) * col (g y)) =
      word (6*n) (fun i => g (i/6) (i%6)) from hh 17
  intro n
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [sum_range_succ,ih,mul_add,mul_one,word,word,sum_range_add]
    refine congrArg (_+·) ?_
    rw [col,word,mul_sum]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [← mul_assoc,← pow_add,show 576*n+96*i=96*(6*n+i) by omega,
      show (6*n+i)/6=n by omega,show (6*n+i)%6=i by omega]

theorem eq {g f : Fn} (h : ∀ y < 17, ∀ j < 6, g y j = f y j) :
    pack g = pack f := by
  rw [as_word,as_word,word,word]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [h _ (by omega) _ (by omega)]

theorem add (g f : Fn) : pack g + pack f = pack (fun y j => g y j + f y j) := by
  rw [as_word,as_word,as_word]
  exact (word_add ..).symm

theorem sub (g f : Fn) : pack g - pack f = pack (fun y j => g y j - f y j) := by
  rw [as_word,as_word,as_word]
  exact (word_sub ..).symm

theorem mul (a : ℤ) (g : Fn) : a * pack g = pack (fun y j => a * g y j) := by
  rw [as_word,as_word]
  exact (word_mul ..).symm

theorem zero : (0 : ℤ) = pack (fun _ _ => 0) := by simp [pack,row,col,word]

theorem factor (f g : ℕ → ℤ) : row f * col g = pack (fun y j => f y * g j) := by
  rw [pack,row,row,sum_mul]
  apply sum_congr rfl
  intro y _
  rw [mul_assoc,col,col,word_mul]

def degree (linear : Bool) (y : ℕ) : ℤ := if linear then y else 1

/-- Position zero in a packet slot is independent of length. -/
def strip (a q : ℕ) (linear : Bool) : ℤ :=
  if q = 0 then row (degree linear)
  else if a ≤ q ∧ q < a+17 then 2^(576*(q-a)) * degree linear (q-a) else 0

theorem strip_eq (a q : ℕ) (linear : Bool) :
    strip a q linear = row (fun y => if q = 0 ∨ q = a+y then degree linear y else 0) := by
  by_cases h : q = 0
  · simp [strip,h]
  simp only [strip,h,false_or,↓reduceIte,row]
  split
  next hq =>
    rw [sum_eq_single_of_mem (q-a) (mem_range.mpr (by omega))]
    · rw [ite_eq_left (by omega)]
    · intro b _ hb
      rw [ite_eq_right (by omega),mul_zero]
  next hq =>
    symm
    apply sum_eq_zero
    intro b hb
    have := mem_range.mp hb
    rw [ite_eq_right (by omega),mul_zero]

def ht (back : Bool) (h : ℕ) := if back then prev 5 h else h

def bars (back : Bool) (j : ℕ) : ℤ :=
  let u := if back && j != 0 then min 5 (j+1) else j
  if j < 6 then ((2:ℕ)^576 - 2^(96*u)) / ((2:ℕ)^96 - 1) else (0:ℕ)

theorem bars_eq (back : Bool) (j : ℕ) :
    bars back j = col (fun h => if j ≤ ht back h then 1 else 0) := by
  by_cases hj : j < 6
  · have aux : ∀ b : Bool, ∀ i : Fin 6, bars b i.val =
        col (fun h => if i.val ≤ ht b h then 1 else 0) := by decide +kernel
    exact aux back ⟨j,hj⟩
  have hz : col (fun h => if j ≤ ht back h then 1 else 0) = 0 := by
    unfold col word
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    have hh : ht back i ≤ i := by unfold ht prev; split_ifs <;> omega
    simp [show ¬ j ≤ ht back i by omega]
  simp [bars,hj,hz]

def plane (a q : ℕ) (lin back : Bool) (j : ℕ) := strip a q lin * bars back j

theorem plane_eq (a q : ℕ) (lin back : Bool) (j : ℕ) :
    plane a q lin back j = pack (fun y h =>
      (if q = 0 ∨ q = a+y then degree lin y else 0) *
        (if j ≤ ht back h then 1 else 0)) := by
  rw [plane,strip_eq,bars_eq,factor]

def unit := plane 0 0 false false 0

theorem unit_eq : unit = pack (fun _ _ => 1) := by
  simp [unit,plane_eq,degree]

end Wilf.Six.Charge.Grid
