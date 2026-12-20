module

public import Wilf.Six.Charge.Rates

/-! Simultaneous incoming and outgoing contributions. -/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Grid
open Scan

variable {X M : Letters} {s : ℕ}

theorem sum {α : Type} (S : Finset α) (g : α → Fn) :
    (∑ i ∈ S, pack (g i)) = pack (fun y h => ∑ i ∈ S, g i y h) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert i S hi ih => simp only [sum_insert hi,ih,add]

theorem sum_of {α : Type} (S : Finset α) (g : α → Fn) (v : α → ℤ)
    (hv : ∀ i, v i = pack (g i)) :
    (∑ i ∈ S, v i) = pack (fun y h => ∑ i ∈ S, g i y h) := by
  simp_rw [hv]
  exact sum _ _

def inbound (C : Packet) (x s k : ℕ) (X : Letters) :=
  let a := s-1
  (∑ i ∈ X, rowCode C x i.val a k false false false) +
    rowCode C x 5 a k true false false +
    s * rowCode C x 6 a k false false true -
    rowCode C x 6 a k true false true

def outbound (C : Packet) (X M : Letters) (s k : ℕ) :=
  ∑ i : Dir, if i ∉ M then
    let z := mask (insert i X)
    rowCode C z i.val s k false true false +
      if i ∉ X then rowCode C z 6 s k false true true else 0
    else 0

def inc (C : Packet) (X : Letters) (k s : ℕ) : Fn := fun y h =>
  let P := C.plan.schedule
  let q := s-1+y
  (∑ i ∈ X, P.edge i X q h k) + y * P.old X q h k +
    s * P.first X q h k - y * P.first X q h k

def out (C : Packet) (X M : Letters) (k s : ℕ) : Fn := fun y h =>
  let P := C.plan.schedule
  let j := prev 5 h
  ∑ i : Dir, if i ∉ M then P.edge i (insert i X) (s+y) j k +
    (if i ∉ X then P.first (insert i X) (s+y) j k else 0) else 0

theorem inbound_eq (C : Packet) (X : Letters) (s k : ℕ) :
    inbound C (mask X) s k X = pack (inc C X k s) := by
  unfold inbound
  simp only [rowCode_eq,degree,Bool.false_eq_true,↓reduceIte,one_mul,pay,ht]
  rw [sum,add,mul,add,sub]
  rfl

theorem outbound_eq (C : Packet) (X M : Letters) (s k : ℕ) :
    outbound C X M s k = pack (out C X M k s) := by
  let P := C.plan.schedule
  apply sum_of univ (fun i y h => if i ∉ M then
    P.edge i (insert i X) (s+y) (prev 5 h) k +
      (if i ∉ X then P.first (insert i X) (s+y) (prev 5 h) k else 0) else 0)
  intro i
  dsimp only
  by_cases hm : i ∉ M
  · by_cases hx : i ∉ X
    · simp only [hm,hx,not_false_eq_true,↓reduceIte,rowCode_eq,degree,ht,pay,
        Bool.false_eq_true,one_mul,add]
      rfl
    · simp only [hm,hx,not_false_eq_true,↓reduceIte,rowCode_eq,degree,ht,pay,
        Bool.false_eq_true,one_mul,add_zero]
      rfl
  · simp only [hm,↓reduceIte]
    exact zero

def mass (a : Bool) (t y : ℕ) := t + if a then y else 0

def oldCost (C : Packet) (x s k t : ℕ) (a : Bool) : ℤ :=
  ((s:ℤ)-t) * rowCode C x 5 s k false true false +
    (if a then 0 else rowCode C x 5 s k true true false)

theorem oldCost_eq (C : Packet) (X : Letters) (s k t : ℕ) (a : Bool) :
    oldCost C (mask X) s k t a =
      pack (fun y h => ((↑(s+y):ℤ)-mass a t y) *
        C.plan.schedule.old X (s+y) (prev 5 h) k) := by
  cases a <;> simp only [oldCost,rowCode_eq,pay,degree,ht,Bool.false_eq_true,↓reduceIte,
    one_mul,add_zero,mul,add] <;> apply eq <;> intro y _ h _ <;>
    simp [mass,Plan.schedule,Packet.plan]; ring

def net (C : Packet) (X M : Letters) (s k t : ℕ) (a : Bool) :=
  outbound C X M s k + oldCost C (mask X) s k t a - inbound C (mask X) s k X

theorem absent_eq (X M : Letters) (l h : ℕ) : (Scan.profile X M l h).absent = M := by
  ext i
  simp only [Data5.absent,Scan.profile,added,mem_union,mem_inter,mem_sdiff,mem_univ]
  tauto

theorem net_eq (C : Packet) (X M : Letters) (t : ℕ) (a : Bool) (hx : 1 ≤ X.card) :
    net C X M X.card M.card t a =
    pack (fun y h => balance C.plan.schedule 5
      (massAt (Scan.profile X M (X.card+y) h) (mass a t y))) := by
  rw [net,outbound_eq,oldCost_eq,inbound_eq,add,sub]
  apply eq
  intro y _ h _
  simp only [out,inc,balance,send,receive,massAt,Scan.profile]
  have hN : (X ∩ M) ∪ ((univ \ X) \ added X M) = M := absent_eq X M 0 0
  simp only [Data5.absent,hN,show X.card+y-1=X.card-1+y by omega,Nat.cast_add]
  ring

end Wilf.Six.Charge.Grid
