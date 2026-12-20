module

public import Wilf.Six.Charge.Share
public import Wilf.Six.Charge.Blocks

/-! Small independent proofs of closed equalities can be elaborated and
replayed with bounded temporary memory. The book predicate retains the
exact order of all records. -/

@[expose] public section
namespace Wilf.Six.Charge.Grid

inductive Done (r : Record) : Prop where
  | intro (p0 : block r 0 = true) (p1 : block r 1 = true)
      (p2 : block r 2 = true) (p3 : block r 3 = true)
      (p4 : block r 4 = true) (p5 : block r 5 = true)
      (p6 : block r 6 = true) (p7 : block r 7 = true)

theorem Done.atBlock {r : Record} (hr : Done r) {j : ℕ} (hj : j < 8) :
    block r j = true := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := hr
  exact Scan.eight (g := block r) a b c d e f g h j hj

inductive Complete : List Record → Prop where
  | nil : Complete []
  | cons {r rs} (h : Done r) (hs : Complete rs) : Complete (r::rs)

theorem Complete.get {r : Record} {rs : List Record} (he : Complete rs) (hr : r ∈ rs) :
    Done r := by
  induction he with
  | nil => simp at hr
  | cons h _ ih =>
    rcases List.mem_cons.mp hr with rfl|ht
    · exact h
    · exact ih ht

end Wilf.Six.Charge.Grid
