module

public import Wilf.Six.Representatives

/-!
For each support representative the 32 light-letter subsets are
checked simultaneously. A set bit creates a local and global proof
obligation for that subset. No symmetry of the prices is assumed.
-/

@[expose] public section
open Finset
namespace Wilf.Six.Orbits
open Sumset

def fours : ℕ := 1753251840

def sizeOfFamily (k : ℕ) := if target k &&& fours == 0 then 3 else 4

def pool (k p : ℕ) : List Entry :=
  sheets.flatten.filter (fun E => (E.family == k || E.family == 0) && E.p == p)

def supplied (m : ℕ) : List Entry → ℕ
  | [] => 0
  | E::L => (if E.lo ≤ m ∧ m ≤ E.hi then E.palette else 0) ||| supplied m L

def needed (p m : ℕ) : ℕ :=
  if p = 3 ∧ 41 ≤ m then 4294967294 else 4294967295

def span (p : ℕ) := if p = 3 then 22 else 57

def stop (p : ℕ) := if p = 3 then 163 else 304

def cover (k : ℕ) :=
  target k == 0 ||
    let p := sizeOfFamily k
    let l := pool k p
    loop (span p) (stop p+1-span p) fun m =>
      ((supplied m l &&& needed p m) == needed p m)

set_option maxHeartbeats 5000000 in
theorem four_iff : ∀ i : Fin 32, fours.testBit i = true ↔ (letters i).card = 4 := by
  decide +kernel

theorem size_correct {k p : ℕ} {F : Family} (hf : FaceFamily F p)
    (h : Represents F (target k)) (hp : 3 ≤ p) (hp' : p ≤ 4) : sizeOfFamily k = p := by
  unfold sizeOfFamily
  rcases Nat.eq_or_lt_of_le hp' with rfl|hl
  · obtain ⟨X,hx,hc⟩ := hf.top
    obtain ⟨i,rfl⟩ := letter_exists X
    have hh := (four_iff i).mpr hc
    have hn : target k &&& fours ≠ 0 := by
      intro he
      have := congrArg (fun n => Nat.testBit n i) he
      simp [hh,(h _ i.isLt).mpr hx] at this
    simp [hn]
  · have he : target k &&& fours = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < 32
      · have hb := four_iff ⟨i,hi⟩
        rw [Nat.testBit_and]
        by_cases ht : (target k).testBit i = true
        · have hh := hf.bound _ ((h _ hi).mp ht)
          have hh' : (letters i).card ≠ 4 := by omega
          have hn : fours.testBit i ≠ true := mt hb.mp hh'
          simp [hn]
        simp [ht]
      have hv : fours < 2^i := lt_of_lt_of_le (by decide : fours < 2^32)
        (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow hv]
    simp [he]
    omega

theorem needed_bit {p m : ℕ} {X : Finset Dir} {x : Fin 32}
    (hs : Selected p m X) (hx : letters x = X) : (needed p m).testBit x = true := by
  have ha : ∀ i : Fin 32, Nat.testBit 4294967295 i = true := by decide +kernel
  have hb : ∀ i : Fin 32, i ≠ 0 → Nat.testBit 4294967294 i = true := by decide +kernel
  unfold needed
  split
  next h =>
    refine hb _ fun he => ?_
    have hne : X.Nonempty := (hs.resolve_left (not_not.mpr h.1)).resolve_left (not_lt.mpr h.2)
    rw [← hx,he] at hne
    exact (by have h₀ : letters 0 = ∅ := by decide +kernel
              simp [h₀] at hne)
  next => exact ha _

theorem supplied_mem {m x : ℕ} {l : List Entry} (h : (supplied m l).testBit x = true) :
    ∃ E ∈ l, E.lo ≤ m ∧ m ≤ E.hi ∧ E.palette.testBit x = true := by
  induction l with
  | nil => simp [supplied] at h
  | cons E L ih =>
    rw [supplied,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      next he => exact ⟨E,List.mem_cons_self,he.1,he.2,h⟩
      next => simp at h
    obtain ⟨A,ha,hA⟩ := ih h
    exact ⟨A,List.mem_cons_of_mem _ ha,hA⟩

theorem select {k p m : ℕ} {X : Finset Dir} {F : Family}
    (hc : cover k = true) (hk : k ∈ representatives) (hf : FaceFamily F p)
    (h : Represents F (target k)) (hp : 3 ≤ p) (hp' : p ≤ 4)
    (hl : span p ≤ m) (hu : m ≤ stop p) (hs : Selected p m X) :
    ∃ (E : Entry) (x : Fin 32), Listed E ∧ E.p = p ∧ (E.family = k ∨ E.family = 0) ∧
      E.lo ≤ m ∧ m ≤ E.hi ∧ E.palette.testBit x = true ∧ letters x = X := by
  obtain ⟨x,hx⟩ := letter_exists X
  have hbit := needed_bit hs hx
  have hnk := (mem_filter.mp hk).2
  simp only [cover,show (target k == 0) = false from beq_eq_false_iff_ne.mpr hnk,
    Bool.false_or,size_correct hf h hp hp'] at hc
  have hm := beq_iff_eq.mp (loop_ok hc hl (by omega))
  have hs' := congrArg (fun n => Nat.testBit n x) hm
  simp only [Nat.testBit_and,hbit,Bool.and_true] at hs'
  obtain ⟨E,hE,ha,hb,hc'⟩ := supplied_mem hs'
  simp only [pool,List.mem_filter,List.mem_flatten,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq] at hE
  exact ⟨E,x,hE.1,hE.2.2,hE.2.1,ha,hb,hc',hx⟩

end Wilf.Six.Orbits
