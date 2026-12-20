module

public import Wilf.Six.Charge.Bounds

/-! No margin tested on these records can cross a 96-bit digit boundary. -/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Lanes
open Scan

def small (r : Record) : Bool :=
  decide (|r.1.1.mass| ≤ 2^60) && r.1.1.tangents.all (fun x => Nat.ble x 1000000) &&
    decide ((r.2.plan.terms.map norm).sum ≤ 2^64)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem small_all : records.all small = true := by decide +kernel

variable {E : Entry} {f : Frame} {C : Packet}

theorem credit_abs (h : E.tangents.all (fun x => Nat.ble x 1000000) = true) (b : ℕ) :
    |creditAt E.value (E.tangents.length+1) b| ≤ (b:ℤ)*1000000 := by
  induction b with
  | zero =>
    have hz : creditAt E.value (E.tangents.length+1) 0 = 0 := by
      apply sum_eq_zero
      intro i hi
      have hh := (mem_Ico.mp hi).1
      exact ite_eq_right (by omega)
    simp [hz]
  | succ b ih =>
    have hv : |E.value (b+1)| ≤ 1000000 := by
      simp only [Entry.value,Nat.add_sub_cancel]
      by_cases hb : b < E.tangents.length
      · have ht := Nat.ble_eq.mp (List.all_eq_true.mp h _ (List.getElem_mem hb))
        simp only [List.getElem?_eq_getElem hb,Option.getD_some,abs_of_nonneg (Int.natCast_nonneg _)]
        exact_mod_cast ht
      · simp [List.getElem?_eq_none (le_of_not_gt hb)]
    rw [sub_eq_iff_eq_add.mp (credit_step E b)]
    apply (abs_add_le ..).trans
    push_cast
    omega

theorem delta_abs (hm : ((E,f),C) ∈ records) (D : Data5) (d : ℕ)
    (hl : D.length ≤ 127) (hh : D.height ≤ 5) (hd : d ≤ 132) :
    |delta E (support E) (light f) C.plan D d| ≤ 2^80 := by
  have hc := List.all_eq_true.mp small_all _ hm
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hno := List.all_eq_true.mp normal_all _ hm
  simp only [normal,Bool.and_eq_true,beq_iff_eq] at hno
  have hp := (Frame.fields (linked_ok (linked_of_record hm))).2.2.2.1
  let W := massAt D d
  have hv : W.lineMass ≤ 137 := by
    have := card_le D.absent
    change D.absent.card + d ≤ 137
    omega
  have hl' : W.depth (light f) E.p ≤ 5 := by
    simp only [W,massAt,Data5.depth]
    split <;> omega
  have hcr := credit_abs hc.1.2 W.lineMass
  have hm' := Nat.mul_le_mul hv hl'
  have hu : (W.lineMass:ℤ) * W.depth (light f) E.p ≤ 137*5 := by exact_mod_cast hm'
  have cost : |(E.interval (support E) (light f) (C.plan.price E (support E))).cost W| ≤ 2^60 := by
    have hpos : (0:ℤ) ≤ W.lineMass * (W.depth (light f) E.p:ℤ) := by positivity
    rw [abs_le] at hcr
    rw [Interval.cost,Entry.interval,abs_le]
    norm_num
    omega
  have ht := total_abs W E.height E.hi C.plan.terms
  have hb := balance_abs C E.height W hl hd
  have price : |C.plan.price E (support E) W| ≤ 2^75 := by
    simp only [Plan.price,hno.2,charge]
    have he : Term.total E.height E.hi (.face {0} 0 :: C.plan.terms) W =
        Term.total E.height E.hi C.plan.terms W := by
      simp [Term.total,Term.charge]
    rw [he]
    refine (abs_add_le ..).trans (((add_le_add (abs_add_le ..) le_rfl)).trans ?_)
    norm_num at hc hb ⊢
    omega
  exact (abs_sub _ _).trans ((add_le_add cost price).trans (by norm_num))

theorem margins_bounded (hm : ((E,f),C) ∈ records) (X M : Letters) (top : Bool) :
    bounded 768 (margin E f C X M top) := by
  intro i hi
  unfold margin
  dsimp only
  split
  · have hh : i/128 ≤ 5 := by omega
    have hl : i%128 ≤ 127 := by omega
    let D := Scan.profile X M (i%128) (i/128)
    have hdm : (if top then highMass D else lowMass D) ≤ 132 := by
      have ho := card_le D.old
      have hlen : D.length ≤ 127 := hl
      unfold lowMass highMass
      split_ifs <;> omega
    have ha := abs_le.mp (delta_abs hm D _ hl hh hdm)
    norm_num [magnitude] at ha ⊢
    exact ⟨le_trans (by decide) ha.1,lt_of_le_of_lt ha.2 (by decide)⟩
  · norm_num [magnitude]

end Wilf.Six.Charge.Lanes
