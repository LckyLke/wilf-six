module

public import Wilf.Six.Charge.Done

/-! From the block comparisons to the actual six-generator statement.
The low mass has slope one just when all supported directions are
missing. The high mass has slope one when at least one is missing. -/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Grid
open Scan Lanes Orbits Sumset

variable {E : Entry} {f : Frame} {C : Packet} {X M : Letters} {y h : ℕ}

theorem probe_eq (E : Entry) (f : Frame) (C : Packet) (X M : Letters) :
    probe E f C X M = test E f C X M := by
  simp only [probe,test,shared_eq]

theorem test_ok (hm : ((E,f),C) ∈ records) (hx : 1 ≤ X.card)
    (ht : test E f C X M = true) (hy : y < 17) (hh : h < 6)
    (hc : X.card+y+h ≤ f.cap X.card) (ha : admits E f X M (X.card+y) h) :
    exactTest E f C.plan X M (X.card+y) h = true := by
  have hb := bits_ok hy hh hc ha
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ht
  have hi (he : (X ∩ M).card ≠ 0) : 0 ≤ entry E f C X M true y h :=
    good_ok hm hx (ht.2.resolve_left he) hy hh hb
  have lo (he : (X ∩ M).card ≠ X.card) : 0 ≤ entry E f C X M false y h :=
    good_ok hm hx (ht.1.resolve_left he) hy hh hb
  simp only [exactTest,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · by_cases he : (X ∩ M).card = X.card
    · simpa only [entry,lowMass,Scan.profile,he,ite_true,mass] using hi (by omega)
    simpa only [entry,lowMass,Scan.profile,he,ite_false,mass,Bool.false_eq_true,
      Nat.add_zero] using lo he
  · by_cases hz : (X ∩ M).card = 0
    · simpa only [entry,highMass,Scan.profile,hz,ite_true,mass,Bool.false_eq_true,
        ite_false,Nat.add_zero] using lo (by omega)
    simpa only [entry,highMass,Scan.profile,hz,ite_false,mass,ite_true,
      Nat.add_sub_cancel_left,add_comm y] using hi hz

theorem done_short (hm : ((E,f),C) ∈ records) (hd : Done ((E,f),C)) :
    Short E f C 17 := by
  intro X hx M ha h hh l hl hs hn hag
  have hblock := hd.atBlock (j := mask X / 4) (by have := mask_lt X; omega)
  have he := loop_ok hblock (i := mask X) (by omega) (by omega)
  change inspect ((E,f),C) (mask X) = true at he
  simp only [inspect,letters_mask,hx,decide_true,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,Nat.ble_eq] at he
  have ht := loop_ok he.2 (i := mask M) (by omega) (mask_lt M)
  simp only [letters_mask,ha,decide_true,Bool.not_true,Bool.false_or,probe_eq] at ht
  have hj : E.height = 5 := (Frame.fields (linked_ok (linked_of_record hm))).2.1
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hs
  have hy : y < 17 := by have := he.1; omega
  have he' := test_ok hm he.1 ht hy (by omega) hn hag
  simp only [exactTest,Bool.and_eq_true,decide_eq_true_eq] at he'
  exact ⟨he'.1,fun _ => he'.2⟩

theorem done_reduced (r : Record) (hm : r ∈ records) (hd : Done r) : Reduced r := by
  obtain ⟨⟨E,f⟩,C⟩ := r
  have hp : E.p ≤ 4 := (Frame.fields (linked_ok (linked_of_record hm))).2.2.2.1
  have hs := Bool.and_eq_true_iff.mp (List.all_eq_true.mp normal_all _ hm)
  have ht := Bool.and_eq_true_iff.mp (List.all_eq_true.mp stable_all _ hm)
  exact ⟨hs.1,17,show E.p < 17 by omega,le_rfl,stationary hp ht.1
    (positive_ok _ _ _ ht.2),done_short hm hd⟩

theorem of_complete (hc : ∀ r ∈ records, Done r) : StatementCheck.Plain 6 :=
  six_of_short fun r hr => done_reduced r hr (hc r hr)

end Wilf.Six.Charge.Grid
