module

public import Wilf.Six.Charge.Balance

/-! The remaining rows are constant or use a few length/height cuts. -/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Grid
open Scan

def point (r : ℕ) := plane 1 r false false 0
def early3 (s : ℕ) :=
  if s = 1 then point 1 + point 2 + point 3
  else if s = 2 then point 1 + point 2
  else if s = 3 then point 1 else 0

theorem point_eq (r : ℕ) (hr : r ≠ 0) :
    point r = pack (fun y _ => if r = 1+y then 1 else 0) := by
  simp [point,plane_eq,hr,degree]

theorem early3_eq (s : ℕ) (hs : 1 ≤ s) :
    early3 s = pack (fun y _ => if s+y ≤ 3 then 1 else 0) := by
  unfold early3
  simp only [point_eq 1 (by decide),point_eq 2 (by decide),point_eq 3 (by decide),add]
  split_ifs <;> first | apply eq | refine zero.trans (eq ?_)
  all_goals intro y _ h _; split_ifs <;> omega

def fee (b : ℕ) (X M : Letters) (s : ℕ) : Term → ℤ
  | .face Z w => if X = Z then w * point 1 else 0
  | .rise q j w =>
    if q = 0 ∨ 5 < j+1 then 0 else
      w * (s * plane s (q+1) false false j - plane s q false false (j+1))
  | .short w => if b ≤ 56 then -(w:ℤ) * early3 s else 0
  | t => Term.charge 5 b (Scan.profile X M 0 0) t * unit

theorem fee_eq (b : ℕ) (X M : Letters) (hx : 1 ≤ X.card) (t : Term) :
    fee b X M X.card t =
      pack (fun y h => Term.charge 5 b (Scan.profile X M (X.card+y) h) t) := by
  cases t with
  | face Z w =>
    by_cases hz : X = Z
    · subst Z
      rw [fee,ite_eq_left rfl,point_eq _ (by decide),mul]
      apply eq
      intro y _ h _
      simp [Term.charge,Scan.profile]
    · rw [fee,ite_eq_right hz,zero]
      simp [Term.charge,Scan.profile,hz]
  | rise q j w =>
    by_cases hq : q = 0 ∨ 5 < j+1
    · rw [fee,ite_eq_left hq,zero]
      simp only [Term.charge,hq,↓reduceIte]
    rw [fee,ite_eq_right hq,plane_eq,plane_eq,mul,sub,mul]
    apply eq
    intro y _ h _
    have hn : q ≠ 0 := fun h => hq (.inl h)
    have hj : ¬ 5 < j+1 := fun h => hq (.inr h)
    simp only [Term.charge,hj,Scan.profile,degree,ht,Bool.false_eq_true,↓reduceIte,
      Nat.succ_ne_zero,hn,false_or]
    by_cases h1 : X.card+y = q+1 <;> by_cases h2 : X.card+y = q <;>
      by_cases h3 : j ≤ h <;> by_cases h4 : j+1 ≤ h <;>
      simp [eq_comm (a := q+1) (b := X.card+y),eq_comm (a := q) (b := X.card+y),
        h1,h2,h3,h4]
  | short w =>
    by_cases hb : b ≤ 56
    · rw [fee,ite_eq_left hb,early3_eq _ hx,mul]
      apply eq
      intro y _ h _
      simp [Term.charge,Scan.profile,hb]
    rw [fee,ite_eq_right hb,zero]
    simp [Term.charge,hb]
  | rank | plane =>
    simp only [fee,unit_eq,mul,mul_one]
    rfl

def fees (b : ℕ) (X M : Letters) (s : ℕ) (L : List Term) :=
  (L.map (fee b X M s)).sum

theorem fees_eq (b : ℕ) (X M : Letters) (hx : 1 ≤ X.card) (L : List Term) :
    fees b X M X.card L =
      pack (fun y h => Term.total 5 b L (Scan.profile X M (X.card+y) h)) := by
  induction L with
  | nil => simp only [fees,Term.total,List.map_nil,List.sum_nil]; exact zero
  | cons t ts ih =>
    unfold fees at *
    rw [List.map_cons,List.sum_cons,fee_eq _ _ _ hx,ih,add]
    simp only [Term.total,List.map_cons,List.sum_cons]

end Wilf.Six.Charge.Grid
