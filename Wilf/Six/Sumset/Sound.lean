module

public import Wilf.Six.Sumset.Normalize

/-! Connect the four bounded loops with arbitrary injective lists of six residues. -/

@[expose] public section
open Finset
namespace Wilf.Six.Sumset

theorem loop_ok {a n : ℕ} {f : ℕ → Bool} (h : loop a n f = true)
    {i : ℕ} (hi : a ≤ i) (hi' : i < a+n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [loop,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (show i ≤ a+n by omega) with he|hl
    · exact he.symm ▸ h.1
    exact ih h.2 hl

theorem pair_ok {m d : ℕ} (ht : tested m = true)
    (hp : 0 < d) (hu : d < m) (hd : d ∣ m) : checkPair m d = true := by
  rw [tested,Bool.and_eq_true] at ht
  by_cases he : d = 1
  · exact he.symm ▸ ht.1
  have hh := loop_ok ht.2 (i := d) (by omega) (by omega)
  simpa [Nat.mod_eq_zero_of_dvd hd] using hh

theorem ordered_ok {m d : ℕ} (hc : checkPair m d = true)
    (x : Fin 6 → ℕ) (hx : StrictMono x) (hm : x 5 < m)
    (hz : x 0 = 0) (hd : x 1 = d) (ha : ∀ i, 1 < i → allowed m d (x i) = true) :
    countS m (∑ i, 512^(x i)) ≤ min (m-1) 48 := by
  have h2 := hx (show (1 : Fin 6) < 2 by decide)
  have h3 := hx (show (2 : Fin 6) < 3 by decide)
  have h4 := hx (show (3 : Fin 6) < 4 by decide)
  have h5 := hx (show (4 : Fin 6) < 5 by decide)
  have e2 := loop_ok hc (i := x 2) (by omega) (by omega)
  simp only [checkFirst,ha 2 (by decide),Bool.not_true,Bool.false_or] at e2
  have e3 := loop_ok e2 (i := x 3) (by omega) (by omega)
  simp only [ha 3 (by decide),Bool.not_true,Bool.false_or] at e3
  have e4 := loop_ok e3 (i := x 4) (by omega) (by omega)
  simp only [ha 4 (by decide),Bool.not_true,Bool.false_or] at e4
  have e5 := loop_ok e4 (i := x 5) (by omega) (by omega)
  simp only [ha 5 (by decide),Bool.not_true,Bool.false_or,candidate,Nat.ble_eq] at e5
  rw [Fin.sum_univ_six,hz,hd,pow_zero]
  exact e5

variable {m : ℕ} [NeZero m]

theorem sorted_ok {f : Fin 6 → ZMod m} {d : ℕ} (hn : Normalized f d)
    (hc : checkPair m d = true) :
    countS m (polynomial f) ≤ min (m-1) 48 := by
  let y (i : Fin 6) := (f i).val
  let e := Tuple.sort y
  let x := y ∘ e
  have hmono : Monotone x := Tuple.monotone_sort y
  have hinj : Function.Injective x := ((ZMod.val_injective m).comp hn.inj).comp e.injective
  have hx : StrictMono x := fun _ _ h => lt_of_le_of_ne (hmono h.le) (hinj.ne h.ne)
  obtain ⟨i,hi⟩ := hn.zero
  obtain ⟨j,hj⟩ := hn.next
  have hz : x 0 = 0 := by
    have h := hmono (Fin.zero_le (e.symm i))
    have hh : x (e.symm i) = 0 := by simp [x,y,hi]
    omega
  have hh : x (e.symm j) = d := by simp [x,y,hj]
  have low (a b : Fin 6) (h : b < a) : d ≤ Nat.gcd (x a - x b) m := by
    have he := hn.gcd (e a) (e b) (e.injective.ne h.ne')
    rw [ZMod.val_sub (show (f (e b)).val ≤ (f (e a)).val from hmono h.le)] at he
    exact he
  have hd : x 1 = d := by
    have hpos := hn.positive
    have he : 1 ≤ e.symm j := by
      by_contra! h
      have hh' : e.symm j = 0 := by omega
      rw [hh',hz] at hh
      omega
    have h1 := hmono he
    have h2 := low 1 0 (by decide)
    rw [hz,Nat.sub_zero] at h2
    have hc' := hx (show (0 : Fin 6) < 1 by decide)
    have h3 := Nat.le_of_dvd (show 0 < x 1 by omega) (Nat.gcd_dvd_left (x 1) m)
    omega
  have ha (a : Fin 6) (h : 1 < a) : allowed m d (x a) = true := by
    have h1 := low a 0 (by omega)
    have h2 := low a 1 h
    rw [hz,Nat.sub_zero] at h1
    rw [hd] at h2
    simp [allowed,h1,h2]
  have he : polynomial f = ∑ i, 512^(x i) := (Equiv.sum_comp e (fun i => 512^(f i).val)).symm
  rw [he]
  exact ordered_ok hc x hx (ZMod.val_lt _) hz hd ha

theorem scan_sound (m : ℕ) (hl : 41 ≤ m) (hu : m ≤ 56) (ht : tested m = true)
    (f : Fin 6 → ZMod m) (hf : Function.Injective f) :
    #(tripleSums f) < m ∧ #(tripleSums f) ≤ 48 := by
  let : NeZero m := ⟨by omega⟩
  obtain ⟨g,d,hn,he⟩ := normalize f hf
  have h := sorted_ok hn (pair_ok ht hn.positive hn.lt hn.divides)
  rw [count_eq hu,he] at h
  omega

end Wilf.Six.Sumset
