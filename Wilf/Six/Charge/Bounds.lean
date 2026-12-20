module

public import Wilf.Six.Charge.Batch

/-! Uniform magnitude estimates for raw packets and prices. The
64-bit format bounds a rate independently of the proposed data. -/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Lanes

theorem card_le (X : Letters) : X.card ≤ 5 := by simpa using card_le_univ X

theorem abs_product {u v a b : ℤ} (hu : |u| ≤ a) (hv : |v| ≤ b) : |u*v| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)

theorem signed_le (z : ℕ) : |Packet.signed z| ≤ (z:ℤ) := by
  simp only [Packet.signed,Nat.shiftRight_eq_div_pow]
  split <;> simp only [abs_neg,abs_of_nonneg (Int.natCast_nonneg _)] <;> omega

theorem read_bound (q n z h k : ℕ) :
    |(Packet.read q z n).1| + steps (Packet.read q z n).2 h k ≤ (n:ℤ)*2^54 := by
  induction n generalizing z with
  | zero => simp [Packet.read,steps]
  | succ n ih =>
    let w := (z >>> 10) &&& (2^54-1)
    have hw : w ≤ 2^54-1 := Nat.and_le_right
    have hu := signed_le w
    have hh := ih (z >>> 64)
    have he := abs_add_le (Packet.read q (z >>> 64) n).1 (Packet.signed w)
    rw [Packet.read]
    unfold Packet.add
    dsimp only
    split
    · split
      · change |(Packet.read q (z >>> 64) n).1 + Packet.signed w| + _ ≤ _
        norm_num at hw hh ⊢
        omega
      · simp only [steps,List.map_cons,List.sum_cons,extra]
        simp only [steps,extra] at hh
        unfold w at hw
        split <;> norm_num at hw hh ⊢ <;> omega
    · norm_num at hh ⊢
      omega

theorem cell_bound (C : Packet) (x i q h k : ℕ) :
    |eval (C.cell x i q) h k| ≤ 2^62 ∧ |steps (C.cell x i q).2 h k| ≤ 2^62 := by
  have hh : |(C.cell x i q).1| + steps (C.cell x i q).2 h k ≤ 2^62 := by
    refine (read_bound q _ _ h k).trans ?_
    have ha : C.code x i &&& 255 ≤ 255 := Nat.and_le_right
    change (↑(C.code x i &&& 255) : ℤ) * 2^54 ≤ _
    norm_num
    omega
  rw [eval,abs_of_nonneg (steps_pos _ _ _)] at *
  have ht := abs_add_le (C.cell x i q).1 (steps (C.cell x i q).2 h k)
  rw [abs_of_nonneg (steps_pos _ _ _)] at ht
  exact ⟨ht.trans hh,(le_add_of_nonneg_left (abs_nonneg _)).trans hh⟩

theorem sum5 {X : Letters} (g : Dir → ℤ) {c : ℤ} (hc : 0 ≤ c)
    (hg : ∀ i, |g i| ≤ c) : |∑ i ∈ X, g i| ≤ 5*c := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_card_nsmul X (fun i => |g i|) c (fun i _ => hg i)
  rw [nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le X) hc)

theorem balance_abs (C : Packet) (J : ℕ) (D : Data5) (hl : D.length ≤ 127)
    (hd : D.mass ≤ 132) : |balance C.plan.schedule J D| ≤ 2^72 := by
  let P := C.plan.schedule
  have he (i Z q h k) : |P.edge i Z q h k| ≤ 2^62 := (cell_bound C _ _ _ _ _).1
  have ho (Z q h k) : |P.old Z q h k| ≤ 2^62 := (cell_bound C _ _ _ _ _).1
  have hf (Z q h k) : |P.first Z q h k| ≤ 2^62 := (cell_bound C _ _ _ _ _).2
  have hs := card_le D.X
  have ha : |send P J D| ≤ 5*(2*2^62)+132*2^62 := by
    refine (abs_add_le _ _).trans (add_le_add (sum5 _ (by norm_num) ?_)
      (abs_product ?_ (ho ..)))
    · intro i
      split
      · rw [two_mul]
        apply (abs_add_le _ _).trans
        apply add_le_add (he ..)
        split
        · exact hf ..
        · norm_num
      · norm_num
    · rw [abs_le]
      omega
  have hb : |receive P D| ≤ 5*2^62 + 132*2^62 + 132*2^62 := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (sum5 _ (by norm_num) (fun _ => he ..)) (abs_product ?_ (ho ..))))
        (abs_product ?_ (hf ..))) <;> rw [abs_le] <;> omega
  exact (abs_sub _ _).trans ((add_le_add ha hb).trans (by norm_num))

def norm : Term → ℤ
  | .face _ w => |w|
  | .plane _ _ w | .rank _ _ w | .rise _ _ w | .short w => w

theorem term_abs (D : Data5) (J b : ℕ) (t : Term) :
    |Term.charge J b D t| ≤ 5 * norm t := by
  cases t with
  | face X w =>
    have := abs_nonneg w
    simp only [Term.charge,norm]
    split
    · omega
    · rw [abs_zero]; omega
  | rank I a w =>
    have h1 := card_le (I ∩ D.absent)
    have h2 := card_le (I \ D.X)
    have h3 := card_le ((I ∩ D.absent) \ D.X)
    rw [Term.charge,norm,mul_comm (5:ℤ)]
    refine abs_product (abs_of_nonneg (Int.natCast_nonneg _)).le ?_
    rw [abs_le]
    split_ifs <;> omega
  | plane i j w =>
    rw [Term.charge,norm,mul_comm (5:ℤ)]
    split
    · simp
    refine abs_product (abs_of_nonneg (Int.natCast_nonneg _)).le ?_
    rw [abs_le]
    split_ifs <;> omega
  | rise q j w =>
    have hs := card_le D.X
    rw [Term.charge,norm,mul_comm (5:ℤ)]
    split
    · simp
    refine abs_product (abs_of_nonneg (Int.natCast_nonneg _)).le ?_
    rw [abs_le]
    split_ifs <;> omega
  | short w => simp only [Term.charge,norm]; split <;> rw [abs_le] <;> omega

theorem total_abs (D : Data5) (J b : ℕ) (L : List Term) :
    |Term.total J b L D| ≤ 5 * (L.map norm).sum := by
  induction L with
  | nil => simp [Term.total]
  | cons t ts ih =>
    simp only [Term.total,List.map_cons,List.sum_cons,mul_add]
    exact (abs_add_le _ _).trans (add_le_add (term_abs ..) ih)

end Wilf.Six.Charge.Lanes
