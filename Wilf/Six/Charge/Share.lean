module

public import Wilf.Six.Charge.Check

/-! Case splitting on the small counts allows the kernel to reuse the
same price for different missing sets with the same cardinality. -/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Grid
open Scan Lanes Orbits Sumset

def atCount (g : ℕ → ℤ) (k : ℕ) :=
  if k == 0 then g 0 else if k == 1 then g 1 else if k == 2 then g 2 else
  if k == 3 then g 3 else if k == 4 then g 4 else if k == 5 then g 5 else
  if k == 6 then g 6 else if k == 7 then g 7 else if k == 8 then g 8 else
  if k == 9 then g 9 else g k

theorem atCount_eq (g : ℕ → ℤ) (k : ℕ) : atCount g k = g k := by
  simp only [atCount,beq_iff_eq]
  split_ifs <;> simp_all

def shared (E : Entry) (f : Frame) (C : Packet) (X M : Letters) (a : Bool) :=
  let s := X.card
  let k := M.card
  let t := (X ∩ M).card
  let p := atCount (fun u => atCount (price E a u) (k+t)) (liftAt E f X)
  let v := atCount (fun i =>
    outbound C X M s i + oldCost C (mask X) s i t a - inbound C (mask X) s i X) k
  p - (E.mass * unit + v + fees E.hi X M s C.plan.terms)

theorem shared_eq (E : Entry) (f : Frame) (C : Packet) (X M : Letters) (a : Bool) :
    shared E f C X M a = total E f C X M a := by
  simp only [shared,atCount_eq,total,net]

def probe (E : Entry) (f : Frame) (C : Packet) (X M : Letters) :=
  let b := bits E f X M
  let t := (X ∩ M).card
  (t == X.card || good b (shared E f C X M false)) &&
  (t == 0 || good b (shared E f C X M true))

def inspect (r : Record) (x : ℕ) :=
  let E := r.1.1
  let X := letters x
  let F := support E
  !(decide (X ∈ F)) ||
    (Nat.ble 1 X.card &&
      loop 0 32 (fun m =>
        let M := letters m
        !(decide (added X M ⊆ links F X)) || probe E r.1.2 r.2 X M))

def block (r : Record) (j : ℕ) := loop (4*j) 4 (inspect r)

end Wilf.Six.Charge.Grid
