module

public import Wilf.Six.Charge.Stationary

/-! Uniform structural conditions for the long words. -/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Scan
open Orbits Sumset

def positiveCheck (E : Entry) (f : Frame) (C : Packet) :=
  loop 0 32 fun x =>
    let X := letters x
    !(decide (X ∈ support E)) ||
    (!(f.choice.mask == 32) && decide (X ⊆ univ \ light f)) ||
    decide (0 ≤ eval (C.cell x 5 16) 0 5)

theorem positive_ok (E : Entry) (f : Frame) (C : Packet)
    (ht : positiveCheck E f C = true) : Positive E f C := by
  intro X hx hact
  have he := loop_ok ht (i := mask X) (by omega) (mask_lt X)
  simp only [letters_mask,hx,decide_true,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq] at he
  rcases he with he|he
  · exact (hact.elim he.1 (fun hn => hn he.2)).elim
  exact he

def stableData (r : Record) := steady r.2 && positiveCheck r.1.1 r.1.2 r.2
def stableBook (t : (List Entry × List Frame) × List Packet) :=
  (bind t.1.1 t.1.2 t.2).all stableData

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem book0 : stableBook ((sheet0,frames0),packets0) = true := by
  decide +kernel

private theorem book1 : stableBook ((sheet1,frames1),packets1) = true := by
  decide +kernel

private theorem book2 : stableBook ((sheet2,frames2),packets2) = true := by
  decide +kernel

private theorem book3 : stableBook ((sheet3,frames3),packets3) = true := by
  decide +kernel

private theorem book4 : stableBook ((sheet4,frames4),packets4) = true := by
  decide +kernel

private theorem book5 : stableBook ((sheet5,frames5),packets5) = true := by
  decide +kernel

private theorem book6 : stableBook ((sheet6,frames6),packets6) = true := by
  decide +kernel

private theorem book7 : stableBook ((sheet7,frames7),packets7) = true := by
  decide +kernel

private theorem book8 : stableBook ((sheet8,frames8),packets8) = true := by
  decide +kernel

private theorem book9 : stableBook ((sheet9,frames9),packets9) = true := by
  decide +kernel

private theorem book10 : stableBook ((sheet10,frames10),packets10) = true := by
  decide +kernel

private theorem book11 : stableBook ((sheet11,frames11),packets11) = true := by
  decide +kernel

private theorem book12 : stableBook ((sheet12,frames12),packets12) = true := by
  decide +kernel

private theorem book13 : stableBook ((sheet13,frames13),packets13) = true := by
  decide +kernel

private theorem book14 : stableBook ((sheet14,frames14),packets14) = true := by
  decide +kernel

private theorem book15 : stableBook ((sheet15,frames15),packets15) = true := by
  decide +kernel

private theorem book16 : stableBook ((sheet16,frames16),packets16) = true := by
  decide +kernel

private theorem book17 : stableBook ((sheet17,frames17),packets17) = true := by
  decide +kernel

private theorem book18 : stableBook ((sheet18,frames18),packets18) = true := by
  decide +kernel

private theorem book19 : stableBook ((sheet19,frames19),packets19) = true := by
  decide +kernel

private theorem book20 : stableBook ((sheet20,frames20),packets20) = true := by
  decide +kernel

private theorem book21 : stableBook ((sheet21,frames21),packets21) = true := by
  decide +kernel

private theorem book22 : stableBook ((sheet22,frames22),packets22) = true := by
  decide +kernel

private theorem book23 : stableBook ((sheet23,frames23),packets23) = true := by
  decide +kernel

private theorem book24 : stableBook ((sheet24,frames24),packets24) = true := by
  decide +kernel

private theorem book25 : stableBook ((sheet25,frames25),packets25) = true := by
  decide +kernel

private theorem book26 : stableBook ((sheet26,frames26),packets26) = true := by
  decide +kernel

private theorem book27 : stableBook ((sheet27,frames27),packets27) = true := by
  decide +kernel

private theorem book28 : stableBook ((sheet28,frames28),packets28) = true := by
  decide +kernel

theorem stable_all : records.all stableData = true := by
  have hh : (tables.zip books).all stableBook = true := by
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

end Wilf.Six.Charge.Scan
