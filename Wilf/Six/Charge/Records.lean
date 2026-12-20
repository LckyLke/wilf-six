module

public import Wilf.Six.Charge.Book0
public import Wilf.Six.Charge.Book1
public import Wilf.Six.Charge.Book2
public import Wilf.Six.Charge.Book3
public import Wilf.Six.Charge.Book4
public import Wilf.Six.Charge.Book5

/-!
These are the actual proposed witnesses for all 568 records. The
indexing proof checks that none of the headers or frames is lost.
The implication at the end of this file still requires the inequalities
on the two extreme masses for each admissible profile.
-/

@[expose] public section
namespace Wilf.Six.Charge

set_option maxRecDepth 8192

def books : List (List Packet) :=
  [packets0,packets1,packets2,packets3,packets4,packets5,packets6,packets7,packets8,packets9,packets10,packets11,packets12,packets13,packets14,packets15,packets16,packets17,packets18,packets19,packets20,packets21,packets22,packets23,packets24,packets25,packets26,packets27,packets28]

def records : List Record :=
  (tables.zip books).flatMap (fun t => bind t.1.1 t.1.2 t.2)

theorem records_count : records.length = 568 := by decide +kernel

theorem headers : records.map Prod.fst = tables.flatMap (fun t => t.1.zip t.2) := by
  have hh : (tables.zip books).all (fun t => Nat.ble (t.1.1.zip t.1.2).length t.2.length) =
      true := by decide +kernel
  have he : (tables.zip books).map Prod.fst = tables := List.map_fst_zip (by decide +kernel)
  have he' := congrArg (List.flatMap (fun t => t.1.zip t.2)) he
  rw [← he',List.flatMap_map,records,List.map_flatMap]
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro t ht
  exact List.map_fst_zip (Nat.ble_eq.mp (List.all_eq_true.mp hh t ht))

theorem record_of_linked {E : Entry} {f : Frame} (h : Linked E f) :
    ∃ C, ((E,f),C) ∈ records := by
  obtain ⟨t,ht,hm⟩ := h
  have hh : (E,f) ∈ records.map Prod.fst := by
    rw [headers]
    exact List.mem_flatMap.mpr ⟨t,ht,hm⟩
  obtain ⟨⟨r,C⟩,hr,he⟩ := List.mem_map.mp hh
  change r = (E,f) at he
  subst r
  exact ⟨C,hr⟩

theorem six_of_pointwise (h : ∀ r ∈ records, Pointwise r) :
    StatementCheck.Plain 6 := by
  apply six_of_comparisons
  intro E f hf
  obtain ⟨C,hC⟩ := record_of_linked hf
  exact comparison_of_pointwise (linked_ok hf) (h _ hC)

end Wilf.Six.Charge
