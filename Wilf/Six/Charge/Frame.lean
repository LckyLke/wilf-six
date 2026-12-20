module

public import Wilf.Six.Charge.Palette

/-! A frame stores a light set, permutation witnesses, and a bound
on length plus height for each support size from one to four. -/

@[expose] public section
open Finset
namespace Wilf.Six.Charge
open Orbits Sumset

structure Frame where
  choice : Choice
  ceilings : ℕ

namespace Frame

def cap (f : Frame) (s : ℕ) := (f.ceilings >>> (7*(s-1))) &&& 127

def ceilingOK (m s n : ℕ) : Bool :=
  Nat.blt 1 n && Nat.ble (4*m*(n-1)) (6*(2^s*(n-s+2))*(n-2))

def ok (E : Entry) (f : Frame) : Bool :=
  f.choice.ok E && E.height == 5 && Nat.blt 0 E.p && Nat.ble E.p 4 &&
  decide (E.tangents.Pairwise (· ≥ ·)) &&
  loop 1 E.p (fun s => ceilingOK E.hi s (f.cap s + 1))

theorem below {m s n l : ℕ} (htest : ceilingOK m s n = true) (hv : Within m s l) :
    l < n := by
  obtain ⟨v,hl,_,h⟩ := hv
  simp only [ceilingOK,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at htest
  by_contra! hh
  have hn : n ≤ v := hh.trans hl
  have ha : (n-2)*(v-1) ≤ (v-2)*(n-1) := by
    have h₁ : v-1 = v-2+1 := by omega
    have h₂ : n-1 = n-2+1 := by omega
    rw [h₁,h₂,mul_add,mul_add,mul_one,mul_one,mul_comm (n-2)]
    omega
  have hb : 6*(2^s*(n-s+2)) ≤ 6*(2^s*(v-s+2)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have hc := Nat.mul_le_mul hb ha
  have hd := Nat.mul_le_mul_right (v-1) htest.2
  have he := Nat.mul_lt_mul_of_pos_right (h (by omega)) (show 0 < n-1 by omega)
  rw [← mul_assoc _ (n-2) (v-1),← mul_assoc _ (v-2) (n-1)] at hc
  rw [mul_right_comm (4*m)] at he
  exact (not_lt_of_ge (hd.trans hc)) he

variable {E : Entry} {f : Frame}

theorem fields (h : ok E f = true) :
    f.choice.ok E = true ∧ E.height = 5 ∧ 0 < E.p ∧ E.p ≤ 4 ∧
    E.tangents.Pairwise (· ≥ ·) ∧
    ∀ s n, 1 ≤ s → s ≤ E.p → Within E.hi s n → n ≤ f.cap s := by
  simp only [ok,Bool.and_eq_true,beq_iff_eq,Nat.blt_eq,Nat.ble_eq,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,
    fun s n hs hp hw => Nat.le_of_lt_succ (below (loop_ok h.2 hs (by omega)) hw)⟩

end Frame

def framed (L : List Entry) (M : List Frame) : Bool :=
  (L.length == M.length) && (L.zip M).all (fun u => Frame.ok u.1 u.2)

theorem framed_mem {L : List Entry} {M : List Frame} {E : Entry}
    (h : framed L M = true) (he : E ∈ L) :
    ∃ f, (E,f) ∈ L.zip M ∧ Frame.ok E f = true := by
  simp only [framed,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  rw [← List.map_fst_zip h.1.le] at he
  obtain ⟨⟨a,b⟩,hm,rfl⟩ := List.mem_map.mp he
  exact ⟨b,hm,h.2 _ hm⟩

end Wilf.Six.Charge
