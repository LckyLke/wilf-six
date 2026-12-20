module

public import Wilf.Six.Charge.Masks
public import Wilf.Six.Charge.Margin
public import Wilf.Six.Charge.StableData

/-! The finite comparison and its implication for the unrestricted statement. -/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Grid
open Scan Lanes Orbits Sumset

def test (E : Entry) (f : Frame) (C : Packet) (X M : Letters) :=
  let b := bits E f X M
  let t := (X ∩ M).card
  (t == X.card || good b (total E f C X M false)) &&
  (t == 0 || good b (total E f C X M true))

def checkX (r : Record) (x : ℕ) :=
  let E := r.1.1
  let X := letters x
  let F := support E
  !(decide (X ∈ F)) ||
    (Nat.ble 1 X.card &&
      loop 0 32 (fun m =>
        let M := letters m
        !(decide (added X M ⊆ links F X)) || test E r.1.2 r.2 X M))

def check (r : Record) := loop 0 32 (checkX r)

end Wilf.Six.Charge.Grid
