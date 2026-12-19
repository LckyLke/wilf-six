module

public import Wilf.Six.Permute

/-!
A support is a five-bit mask. The bit in position i of a family code
specifies whether support i occurs. The traversal below processes each
support after its proper subsets. Only the soundness of the pruning rules
is needed for coverage.
-/

@[expose] public section
open Finset
namespace Wilf.Six.Orbits

def letters (i : ℕ) : Finset Dir := univ.filter (fun j => i.testBit j.val)

def Represents (F : Family) (v : ℕ) :=
  ∀ i < 32, v.testBit i = true ↔ letters i ∈ F

def forced (i : ℕ) := Nat.testBit 65814 i

def forbidden (i : ℕ) := (i == 0 || i == 31)

def high : ℕ := 4276676736

def required (i : ℕ) : ℕ :=
  (73383767078512597489997930491942830820612382247086802021159663592324082724995586776655238552292733777095339621612674418287936444199664655291553515864258785618627266634733469264944212442882591198174657883593569789449356979493838556953114537629481825431131219428662229687014275624578333434294224681361886674944 >>> (32*i)) &&& 4294967295

def eligible (v i : ℕ) : Bool := ((required i &&& v) == required i)

def walk (test : ℕ → Bool) (start v : ℕ) : ℕ → Bool
  | 0 => (v &&& high == 0) || test v
  | n+1 =>
    (forced start || walk test (start+1) v n) &&
      (forbidden start || !(eligible v start) ||
       walk test (start+1) (v ||| 2^start) n)

set_option maxHeartbeats 5000000 in
theorem letter_injective : ∀ i j : Fin 32, letters i = letters j → i = j := by
  decide +kernel

theorem letter_exists (X : Finset Dir) : ∃ i : Fin 32, letters i = X := by
  have hb : Function.Bijective (fun i : Fin 32 => letters i) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
    · exact fun _ _ => letter_injective _ _
    · simp [Fintype.card_finset]
  exact hb.surjective X

set_option maxHeartbeats 5000000 in
theorem bounds : ∀ i : Fin 32,
    (forced i = true → (letters i).card = 1) ∧
    (forbidden i = true → (letters i).card = 0 ∨ (letters i).card = 5) ∧
    (3 ≤ (letters i).card → high.testBit i = true) ∧
    (required i < 2^32) ∧
    (∀ j : Fin 32, (required i).testBit j = true →
      j < i ∧ (letters j).Nonempty ∧ letters j ⊆ letters i) := by
  decide +kernel

variable {F : Family} {p v i : ℕ}

def Prefix (F : Family) (v i : ℕ) :=
  ∀ j < i, v.testBit j = true ↔ letters j ∈ F

theorem eligible_of_mem (hf : FaceFamily F p) (hi : i < 32)
    (hp : Prefix F v i) (hx : letters i ∈ F) : eligible v i = true := by
  unfold eligible
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases hj : (required i).testBit j = true
  · have hh := (bounds ⟨i,hi⟩).2.2.2
    have hu : j < 32 := by
      by_contra! h
      have hle : required i < 2^j := lt_of_lt_of_le hh.1
        (Nat.pow_le_pow_right (by decide) h)
      rw [Nat.testBit_lt_two_pow hle] at hj
      contradiction
    obtain ⟨hl,hn,hs⟩ := hh.2 ⟨j,hu⟩ hj
    have h := (hp j hl).mpr (hf.closed _ hx _ hs hn)
    simp [h]
  · simp [hj]

theorem Prefix.add (hp : Prefix F v i) (hx : letters i ∈ F) :
    Prefix F (v ||| 2^i) (i+1) := by
  intro j hj
  rw [Nat.testBit_or,Nat.testBit_two_pow]
  by_cases he : j = i
  · simp [he,hx]
  · simp [Ne.symm he,hp j (by omega)]

theorem Prefix.skip (hp : Prefix F v i) (hv : v < 2^i) (hx : letters i ∉ F) :
    Prefix F v (i+1) := by
  intro j hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hl
  · simp [Nat.testBit_lt_two_pow hv,hx]
  exact hp _ hl

theorem top_hit (hf : FaceFamily F p) (hp : 3 ≤ p) (hv : Represents F v) :
    v &&& high ≠ 0 := by
  obtain ⟨X,hx,hc⟩ := hf.top
  obtain ⟨i,rfl⟩ := letter_exists X
  have hh := (bounds i).2.2.1 (hp.trans_eq hc.symm)
  intro he
  have := congrArg (fun n => Nat.testBit n i) he
  simp [hh,(hv _ i.isLt).mpr hx] at this

theorem walk_sound {test : ℕ → Bool} (hf : FaceFamily F p) (hlo : 3 ≤ p) (hu : p ≤ 4)
    {n : ℕ} (hi : i+n = 32) (hp : Prefix F v i) (hv : v < 2^i)
    (ht : walk test i v n = true) : ∃ w, Represents F w ∧ test w = true := by
  induction n generalizing i v with
  | zero =>
    simp only [Nat.add_zero] at hi
    subst i
    exact ⟨v,hp,by simpa [walk,top_hit hf hlo hp] using ht⟩
  | succ n ih =>
    have hlt : i < 32 := by omega
    have hb := bounds ⟨i,hlt⟩
    rw [walk,Bool.and_eq_true] at ht
    by_cases hx : letters i ∈ F
    · have hnot : forbidden i ≠ true := by
        intro he
        have h1 := card_pos.mpr (hf.nonempty _ hx)
        have h2 := (hf.bound _ hx).trans hu
        rcases hb.2.1 he with he'|he' <;> change (letters i).card = _ at he' <;> omega
      have ha := eligible_of_mem hf hlt hp hx
      refine ih (i := i+1) (by omega) (hp.add hx) ?_ ?_
      · rw [pow_succ]
        have : v ||| 2^i ≤ v + 2^i := Nat.or_le_add
        omega
      · simpa [hnot,ha] using ht.2
    · have hn : forced i ≠ true := by
        intro he
        obtain ⟨j,hj⟩ := card_eq_one.mp (hb.1 he)
        exact hx (hj.symm ▸ hf.singles j)
      refine ih (i := i+1) (by omega) (hp.skip hv hx) ?_ ?_
      · rw [pow_succ]
        omega
      · simpa [hn] using ht.1

end Wilf.Six.Orbits
