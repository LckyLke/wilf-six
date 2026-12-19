module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
namespace Wilf.R45

/-- Subwords are indexed by a finite type. The equivalence pairs
    complementary subwords, and w counts their semigroup weights.
    L is the number of elements below c. -/
theorem subwords {α : Type*} [Fintype α] (σ : α ≃ α) (w count : α → ℤ)
    (m c L : ℤ) (hm : 0 < m)
    (hcount : ∀ a, c ≤ w a + m*count a)
    (hpair : ∀ a, w a + w (σ a) ≤ c+m-1)
    (htotal : (∑ a, count a) ≤ L) :
    (Fintype.card α : ℤ)*(c-m+1) ≤ 2*m*L := by
  have hh : ∀ a, c-m+1 ≤ m*(count a + count (σ a)) := by
    intro a
    linarith [hcount a, hcount (σ a), hpair a]
  have hs := sum_le_sum (s := (univ : Finset α)) (fun a _ => hh a)
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_add_distrib,
      Equiv.sum_comp σ count] at hs
  linarith [mul_le_mul_of_nonneg_left htotal hm.le]

/-- Concentrating excess multiplicity on one of two positive
    exponents can only decrease the number of subwords. -/
theorem product_step (u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    2*(u+v) ≤ (u+1)*(v+1) := by
  have hx : 0 ≤ (u-1)*(v-1) := Nat.zero_le _
  have hu' : u = (u-1)+1 := by omega
  have hv' : v = (v-1)+1 := by omega
  conv => lhs; rw [hu', hv']
  conv => rhs; rw [hu', hv']
  nlinarith only [hx]

/-- Product lower bound for an arbitrary list of positive exponents.
    An exponent x+1 is represented by x in this list. -/
theorem box_product (x : ℕ) (xs : List ℕ) :
    2^xs.length * (x + xs.sum + 2) ≤ (x+2) * (xs.map (· + 2)).prod := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [List.length_cons, List.sum_cons, List.map_cons, List.prod_cons]
    have hp : 2*(x+y+2) ≤ (x+2)*(y+2) := by
      linarith [product_step (x+1) (y+1) (by omega) (by omega)]
    calc
      _ = 2 * (2^ys.length * ((x+y)+ys.sum+2)) := by rw [pow_succ]; ring
      _ ≤ 2 * ((x+y+2) * (ys.map (· + 2)).prod) :=
        Nat.mul_le_mul_left 2 (ih (x+y))
      _ = 2*(x+y+2) * (ys.map (· + 2)).prod := by ring
      _ ≤ (x+2)*(y+2) * (ys.map (· + 2)).prod := Nat.mul_le_mul_right _ hp
      _ = _ := by ring

/-- Necessary inequality for a counterexample, after imposing the
    conductor lower bound q*m ≤ c and multiplicity upper bound m ≤ M. -/
theorem cap (e m c L B D q M : ℤ)
    (he : 0 < e) (hm : 0 < m) (hq : 1 ≤ q) (hc : q*m ≤ c)
    (hbad : e*L < c) (hsize : 0 ≤ D) (hsub : D ≤ B)
    (hbox : B*(c-m+1) ≤ 2*m*L) (hbound : m ≤ M) :
    e*D*(q-1) < 2*M*q := by
  have hq' : 0 < q := by omega
  have hc' : 0 < c := lt_of_lt_of_le (mul_pos hq' hm) hc
  have hcm : m ≤ c := le_trans (by nlinarith : m ≤ q*m) hc
  have h₁ : D*(c-m) ≤ 2*m*L := by
    linarith [mul_le_mul_of_nonneg_right hsub (sub_nonneg.mpr hcm)]
  have h₂ : e*D*(c-m) < 2*m*c := by
    linarith [mul_le_mul_of_nonneg_left h₁ he.le,
      mul_lt_mul_of_pos_left hbad hm]
  have h₃ : (q-1)*c ≤ q*(c-m) := by linarith
  apply lt_of_mul_lt_mul_right _ hc'.le
  linarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ e*D by positivity),
    mul_lt_mul_of_pos_right h₂ hq', mul_le_mul_of_nonneg_right hbound
      (show 0 ≤ q*c by positivity)]

/-- The endpoint checks for a linear integer certificate suffice
    throughout the interval, whichever sign G has. -/
theorem close (W G B m lo hi U : ℤ)
    (hl : lo ≤ m) (hh : m ≤ hi) (hu : 0 < U)
    (hlo : B < G*lo) (hhi : B < G*hi)
    (h : G*m-B ≤ 2*U^2*(W+1)) : 0 ≤ W := by
  have hpos : B < G*m := by
    rcases le_total 0 G with hg | hg
    · exact hlo.trans_le (mul_le_mul_of_nonneg_left hl hg)
    · exact hhi.trans_le (mul_le_mul_of_nonpos_left hh hg)
  by_contra! hneg
  have ht : W+1 ≤ 0 := by omega
  linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*U^2 by positivity) ht]

end Wilf.R45
#print axioms Wilf.R45.subwords
#print axioms Wilf.R45.product_step
#print axioms Wilf.R45.box_product
#print axioms Wilf.R45.cap
#print axioms Wilf.R45.close
