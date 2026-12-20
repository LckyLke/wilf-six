module

public import Wilf.Six.Charge.Cost
public import Wilf.Six.Charge.Fees

/-! The integer computed by the fast check represents all 102 margins.
The unused positions are bounded too, so no carry can corrupt a test. -/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Grid
open Scan Lanes

variable {E : Entry} {f : Frame} {C : Packet} {X M : Letters}

def total (E : Entry) (f : Frame) (C : Packet) (X M : Letters) (a : Bool) :=
  let s := X.card
  let k := M.card
  let t := (X ∩ M).card
  price E a (liftAt E f X) (k+t) -
    (E.mass * unit + net C X M s k t a + fees E.hi X M s C.plan.terms)

def entry (E : Entry) (f : Frame) (C : Packet) (X M : Letters) (a : Bool) : Fn :=
  fun y h => delta E (support E) (light f) C.plan (Scan.profile X M (X.card+y) h)
    (mass a (X ∩ M).card y)

theorem total_eq (hm : ((E,f),C) ∈ records) (X M : Letters)
    (a : Bool) (hx : 1 ≤ X.card) : total E f C X M a = pack (entry E f C X M a) := by
  have ho := Frame.fields (linked_ok (linked_of_record hm))
  have hz : C.plan.correction E (support E) = 0 :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp normal_all _ hm)).2
  dsimp only [total]
  rw [price_eq _ _ _ _ (lift_lt _ _ _ ho.2.2.2.1 hx),unit_eq,mul,net_eq _ _ _ _ _ hx,
    fees_eq _ _ _ hx,add,add,sub]
  apply eq
  intro y _ h _
  let D := Scan.profile X M (X.card+y) h
  have he (d : ℕ) : (massAt D d).lineMass = M.card+d := by
    change D.absent.card+d = _
    rw [absent_eq]
  have hd (d : ℕ) : (massAt D d).depth (light f) E.p = max h (liftAt E f X-y) := by
    simp only [D,massAt,Scan.profile,Data5.depth,liftAt]
    split <;> simp [Nat.sub_sub]
  have ht (d : ℕ) : Term.total E.height E.hi
      (.face {0} 0 :: C.plan.terms) (massAt D d) =
      Term.total 5 E.hi C.plan.terms D := by
    rw [term_mass,show E.height = 5 from ho.2.1]
    simp [Term.total,Term.charge]
  unfold D at he hd ht
  unfold entry delta
  simp only [Interval.cost,Entry.interval,Plan.price,charge,hz,he,hd,ht,mul_one]
  rw [show E.height = 5 from ho.2.1]
  simp only [mass,← Nat.add_assoc]
  rfl

theorem entry_bound (hm : ((E,f),C) ∈ records) (X M : Letters) (a : Bool) :
    bounded 102 (fun i => entry E f C X M a (i/6) (i%6)) := by
  intro i hi
  have hx := card_le X
  have ht := card_le (X ∩ M)
  have he := abs_le.mp (delta_abs hm (Scan.profile X M (X.card+i/6) (i%6))
    (mass a (X ∩ M).card (i/6)) (by simp only [Scan.profile]; omega)
    (by simp only [Scan.profile]; omega) (by unfold mass; split <;> omega))
  unfold entry
  norm_num [magnitude] at he ⊢
  exact ⟨le_trans (by decide) he.1,lt_of_le_of_lt he.2 (by decide)⟩

def good (bits : ℕ) (v : ℤ) := ((v + signs 102).toNat &&& bits) == bits

theorem good_ok (hm : ((E,f),C) ∈ records) (hx : 1 ≤ X.card)
    {a : Bool} {bits y h : ℕ} (ht : good bits (total E f C X M a) = true)
    (hy : y < 17) (hh : h < 6) (hb : bits.testBit (95+96*(6*y+h)) = true) :
    0 ≤ entry E f C X M a y h := by
  unfold good at ht
  rw [signs_eq] at ht
  have ok := sound ((total_eq hm X M a hx).trans (as_word _)) (entry_bound hm X M a)
    ht (by omega : 6*y+h < 102) hb
  rwa [show (6*y+h)/6 = y by omega,show (6*y+h)%6 = h by omega] at ok

end Wilf.Six.Charge.Grid
