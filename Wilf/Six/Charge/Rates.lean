module

public import Wilf.Six.Charge.Grid

/-! Compile each sparse slot directly into its contributions to the
102 length and height positions. A constant slot is ignored for a
first-letter rate. -/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Grid

def piece (z a k : ℕ) (lin back first : Bool) : ℤ :=
  let q := z &&& 15
  let j := (z >>> 4) &&& 7
  let v := (z >>> 10) &&& (2^54 - 1)
  if j = 7 then
    if first then 0 else Packet.signed v * plane a q lin back 0
  else if k ≤ (z >>> 7) &&& 7 then v * plane a q lin back j
  else 0

def pay (first : Bool) (R : ℤ × List Jump) (h k : ℕ) :=
  if first then steps R.2 h k else eval R h k

theorem piece_eq (z a k : ℕ) (lin back first : Bool) (R : ℕ → ℤ × List Jump) :
    piece z a k lin back first =
      pack (fun y h => degree lin y *
        (pay first (Packet.add z (a+y) (R y)) (ht back h) k -
          pay first (R y) (ht back h) k)) := by
  unfold piece
  dsimp only
  split_ifs with hj hf hk
  all_goals
    first | rw [plane_eq,mul] | rw [zero]
    apply eq
    intro y _ h _
    simp only [Packet.add,pay,eval,steps,extra,Nat.zero_le,
      ite_true]
    split_ifs <;> (try simp_all only [List.map_cons,List.sum_cons,and_true,and_false,ite_true,ite_false]) <;> ring

def emit (a k : ℕ) (lin back first : Bool) (z : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => piece z a k lin back first + emit a k lin back first (z >>> 64) n

theorem emit_eq (a k : ℕ) (lin back first : Bool) (z n : ℕ) :
    emit a k lin back first z n =
    pack (fun y h => degree lin y * pay first (Packet.read (a+y) z n) (ht back h) k) := by
  induction n generalizing z with
  | zero =>
    simp [emit,Packet.read,pay,steps,eval,← zero]
  | succ n ih =>
    rw [emit,ih,piece_eq _ _ _ _ _ _ (fun y => Packet.read (a+y) (z >>> 64) n),add]
    apply eq
    intro y _ h _
    rw [Packet.read]
    ring

def rowCode (C : Packet) (x i a k : ℕ) (lin back first : Bool) :=
  let z := C.code x i
  emit a k lin back first (z >>> 8) (z &&& 255)

theorem rowCode_eq (C : Packet) (x i a k : ℕ) (lin back first : Bool) :
    rowCode C x i a k lin back first =
      pack (fun y h => degree lin y * pay first (C.cell x i (a+y)) (ht back h) k) :=
  emit_eq ..

end Wilf.Six.Charge.Grid
