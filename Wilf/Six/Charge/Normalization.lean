module

public import Wilf.Six.Charge.Evaluate

/-!
For the proposed schedules the correcting singleton coefficient is
always zero. In particular the constant term used by the endpoint
proof agrees with the rows decoded from each price packet. The two
generic records have only singleton face terms.
-/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Scan
open Orbits

def normal (r : Record) : Bool :=
  let E := r.1.1
  let B := r.2.plan
  safe E B && (B.correction E (support E) == 0)

def calibrated (t : (List Entry × List Frame) × List Packet) :=
  (bind t.1.1 t.1.2 t.2).all normal

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

private theorem book0 : calibrated ((sheet0,frames0),packets0) = true := by
  decide +kernel

private theorem book1 : calibrated ((sheet1,frames1),packets1) = true := by
  decide +kernel

private theorem book2 : calibrated ((sheet2,frames2),packets2) = true := by
  decide +kernel

private theorem book3 : calibrated ((sheet3,frames3),packets3) = true := by
  decide +kernel

private theorem book4 : calibrated ((sheet4,frames4),packets4) = true := by
  decide +kernel

private theorem book5 : calibrated ((sheet5,frames5),packets5) = true := by
  decide +kernel

private theorem book6 : calibrated ((sheet6,frames6),packets6) = true := by
  decide +kernel

private theorem book7 : calibrated ((sheet7,frames7),packets7) = true := by
  decide +kernel

private theorem book8 : calibrated ((sheet8,frames8),packets8) = true := by
  decide +kernel

private theorem book9 : calibrated ((sheet9,frames9),packets9) = true := by
  decide +kernel

private theorem book10 : calibrated ((sheet10,frames10),packets10) = true := by
  decide +kernel

private theorem book11 : calibrated ((sheet11,frames11),packets11) = true := by
  decide +kernel

private theorem book12 : calibrated ((sheet12,frames12),packets12) = true := by
  decide +kernel

private theorem book13 : calibrated ((sheet13,frames13),packets13) = true := by
  decide +kernel

private theorem book14 : calibrated ((sheet14,frames14),packets14) = true := by
  decide +kernel

private theorem book15 : calibrated ((sheet15,frames15),packets15) = true := by
  decide +kernel

private theorem book16 : calibrated ((sheet16,frames16),packets16) = true := by
  decide +kernel

private theorem book17 : calibrated ((sheet17,frames17),packets17) = true := by
  decide +kernel

private theorem book18 : calibrated ((sheet18,frames18),packets18) = true := by
  decide +kernel

private theorem book19 : calibrated ((sheet19,frames19),packets19) = true := by
  decide +kernel

private theorem book20 : calibrated ((sheet20,frames20),packets20) = true := by
  decide +kernel

private theorem book21 : calibrated ((sheet21,frames21),packets21) = true := by
  decide +kernel

private theorem book22 : calibrated ((sheet22,frames22),packets22) = true := by
  decide +kernel

private theorem book23 : calibrated ((sheet23,frames23),packets23) = true := by
  decide +kernel

private theorem book24 : calibrated ((sheet24,frames24),packets24) = true := by
  decide +kernel

private theorem book25 : calibrated ((sheet25,frames25),packets25) = true := by
  decide +kernel

private theorem book26 : calibrated ((sheet26,frames26),packets26) = true := by
  decide +kernel

private theorem book27 : calibrated ((sheet27,frames27),packets27) = true := by
  decide +kernel

private theorem book28 : calibrated ((sheet28,frames28),packets28) = true := by
  decide +kernel

theorem normal_all : records.all normal = true := by
  have hh : (tables.zip books).all calibrated = true := by
    simp only [tables,books,List.zip_cons_cons,List.zip_nil_left,List.all_cons,List.all_nil,
      Bool.and_self,
      book0, book1, book2, book3, book4,
      book5, book6, book7, book8, book9,
      book10, book11, book12, book13, book14,
      book15, book16, book17, book18, book19,
      book20, book21, book22, book23, book24,
      book25, book26, book27, book28]
  rw [records,List.all_eq_true]
  intro r hr
  obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp hr
  exact List.all_eq_true.mp (List.all_eq_true.mp hh t ht) r hr

theorem correction_zero {E : Entry} {f : Frame} {C : Packet}
    (hm : ((E,f),C) ∈ records) {F : Family}
    (hf : FaceFamily F E.p) (hF : E.family ≠ 0 → Represents F (target E.family)) :
    C.plan.correction E F = 0 := by
  have hh := List.all_eq_true.mp normal_all _ hm
  simp only [normal,Bool.and_eq_true,beq_iff_eq,Plan.correction] at hh
  rw [floor_eq hf hF hh.1] at hh
  exact hh.2

theorem packet_rows {E : Entry} {f : Frame} {C : Packet}
    (hm : ((E,f),C) ∈ records) {F : Family}
    (hf : FaceFamily F E.p) (hF : E.family ≠ 0 → Represents F (target E.family))
    (Y : Letters) :
    (E.interval F Y (charge E C.plan.schedule C.plan.terms)).Rows := by
  have hh := correction_zero hm hf hF
  unfold Plan.correction at hh
  apply Charge.rows Y (C.plan.sound _)
  omega

end Wilf.Six.Charge.Scan
