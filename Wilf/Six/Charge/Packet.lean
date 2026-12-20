module

public import Wilf.Six.Charge.Mass

/-!
Decoding the proposed plans. A packet is inert data. No claim about its
source is needed for the global inequality. The first field indexes
the distinct rows by support and type. Each row begins with a count,
then uses 64 bits for each coefficient. The low ten bits describe the
length, height and missing-letter cut. Height seven selects a signed
constant coefficient. Length zero applies to every source length.
-/

@[expose] public section
open Finset
namespace Wilf.Six.Charge
open Orbits

def mask (X : Letters) := ∑ i ∈ X, 2^i.val

theorem mask_letters : ∀ i : Fin 32, mask (letters i) = i.val := by decide +kernel

theorem letters_mask (X : Letters) : letters (mask X) = X := by
  obtain ⟨i,rfl⟩ := letter_exists X
  rw [mask_letters]

theorem mask_lt (X : Letters) : mask X < 32 := by
  obtain ⟨i,rfl⟩ := letter_exists X
  rw [mask_letters]
  exact i.isLt

structure Packet where
  index : ℕ
  rows : List ℕ
  terms : List ℕ

namespace Packet

def signed (z : ℕ) : ℤ := if z.testBit 0 then -(z >>> 1 : ℕ) else (z >>> 1 : ℕ)

def item (z : ℕ) : Term :=
  let u := (z >>> 3) &&& 31
  let v := (z >>> 8) &&& 7
  let w := z >>> 11
  match z &&& 7 with
  | 0 => .face (letters u) (signed w)
  | 1 => .rank (letters u) v w
  | 2 => .plane ⟨u%5, Nat.mod_lt _ (by decide)⟩ ⟨v%5, Nat.mod_lt _ (by decide)⟩ w
  | 3 => .rise u v w
  | _ => .short w

def add (z q : ℕ) (r : ℤ × List Jump) : ℤ × List Jump :=
  let l := z &&& 15
  let j := (z >>> 4) &&& 7
  let a := (z >>> 7) &&& 7
  let w := (z >>> 10) &&& (2^54 - 1)
  if l = 0 ∨ l = q then
    if j = 7 then (r.1 + signed w,r.2) else (r.1,⟨j,a,w⟩::r.2)
  else r

def read (q z : ℕ) : ℕ → ℤ × List Jump
  | 0 => (0,[])
  | n+1 => add z q (read q (z >>> 64) n)

def code (C : Packet) (x i : ℕ) :=
  let k := (C.index >>> (8*(7*x+i))) &&& 255
  if k = 0 then 0 else C.rows[k-1]?.getD 0

def cell (C : Packet) (x i q : ℕ) : ℤ × List Jump :=
  let z := C.code x i
  read q (z >>> 8) (z &&& 255)

def plan (C : Packet) : Plan where
  edge := fun i Z => C.cell (mask Z) i.val
  old := fun Z => C.cell (mask Z) 5
  first := fun Z q => (C.cell (mask Z) 6 q).2
  terms := C.terms.map item

theorem rows_bound (C : Packet) (E : Entry) (F : Family) (Y : Letters)
    (hf : FaceFamily F E.p) : (E.interval F Y (C.plan.price E F)).Rows :=
  C.plan.rows _ _ _ (hf.singles 0)

end Packet

/-- Each header is matched with one concrete plan. -/
def bind (L : List Entry) (M : List Frame) (C : List Packet) :=
  (L.zip M).zip C

abbrev Record := (Entry × Frame) × Packet

def Pointwise (r : Record) : Prop :=
  let E := r.1.1
  let f := r.1.2
  let B := r.2.plan
  ∀ F, FaceFamily F E.p → (E.family ≠ 0 → Represents F (target E.family)) →
  ∀ Y, f.choice.permits Y →
  ∀ D, InDomain F Y E.p E.height E.hi D →
    0 ≤ delta E F Y B D (lowMass D) ∧ 0 ≤ delta E F Y B D (highMass D)

theorem comparison_of_pointwise {E : Entry} {f : Frame} {C : Packet}
    (ho : Frame.ok E f = true) (h : Pointwise ((E,f),C)) :
    Comparison E f.choice := by
  intro F hf hF
  exact ⟨C.plan,fun Y hy => fits_of_extremes ho (h F hf hF Y hy)⟩

end Wilf.Six.Charge
