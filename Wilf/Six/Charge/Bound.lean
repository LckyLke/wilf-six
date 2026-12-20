module

public import Wilf.Six.Charge.Terms

/-!
All global inequalities needed by a schedule are proved here. The constant
term can be normalized by a signed charge on the singleton {0}, since the
word with this support and length one occurs exactly once. This allows
even a schedule read from untrusted data to be tested purely locally.
-/

@[expose] public section
open Finset
namespace Wilf.Six.Charge
open NumSgp R29

def charge (E : Entry) (P : Schedule) (L : List Term) (D : Data5) : ℤ :=
  E.mass + balance P E.height D + Term.total E.height E.hi L D

theorem rows {E : Entry} {P : Schedule} {L : List Term} {F : Family} (light : Letters)
    (h : Sound P E.height)
    (hc : E.offset ≤ Term.floorSum F E.hi L - start P E.height) :
    (E.interval F light (charge E P L)).Rows := by
  intro S σ A e hA _ hm _ hf _
  change renameFamily e (faces A) = F at hf
  change S.mult ≤ E.hi at hm
  have ht := Term.total_bound hA E.height E.hi hm e L
  rw [hf] at ht
  have hb := balance_bound h A e
  have hm' : (∑ _u ∈ pts A, E.mass) = E.mass * ((S.mult : ℤ)-1) := by
    rw [sum_const,nsmul_eq_mul,pts,card_erase_of_mem A.zero,stairN_card hA,
        Nat.cast_sub S.mult_pos,Nat.cast_one,mul_comm]
  change E.mass * ((S.mult : ℤ)-1) + E.offset ≤
    ∑ u ∈ pts A, charge E P L (atWord A E.height e u)
  simp only [charge,sum_add_distrib,hm']
  linarith

/-- A nonnegative upward jump is triggered by sufficient height
and sufficiently few absent letters. -/
structure Jump where
  height : ℕ
  limit : ℕ
  weight : ℕ

def extra (j : Jump) (h k : ℕ) : ℤ :=
  if j.height ≤ h ∧ k ≤ j.limit then j.weight else 0

def steps (l : List Jump) (h k : ℕ) : ℤ :=
  (l.map (fun j => extra j h k)).sum

theorem steps_mono (l : List Jump) {a b k t : ℕ} (hab : a ≤ b) (hkt : k ≤ t) :
    steps l a t ≤ steps l b k := by
  induction l with
  | nil => exact le_rfl
  | cons j l ih =>
    simp only [steps,List.map_cons,List.sum_cons]
    refine add_le_add ?_ ih
    unfold extra
    split_ifs <;> omega

theorem steps_pos (l : List Jump) (h k : ℕ) : 0 ≤ steps l h k := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  unfold extra
  split <;> simp

structure Plan where
  edge : Dir → Letters → ℕ → ℤ × List Jump
  old : Letters → ℕ → ℤ × List Jump
  first : Letters → ℕ → List Jump
  terms : List Term

def eval (z : ℤ × List Jump) (h k : ℕ) : ℤ := z.1 + steps z.2 h k

namespace Plan

def schedule (B : Plan) : Schedule :=
  ⟨fun i Z q => eval (B.edge i Z q), fun Z q => eval (B.old Z q),
   fun Z q => steps (B.first Z q)⟩

theorem sound (B : Plan) (J : ℕ) : Sound B.schedule J :=
  ⟨fun _ _ _ _ _ _ _ ha _ hk _ => add_le_add le_rfl (steps_mono _ ha hk),
   fun _ _ _ _ _ _ ha _ hk _ => add_le_add le_rfl (steps_mono _ ha hk),
   fun _ _ _ _ _ _ ha _ hk _ => steps_mono _ ha hk,
   fun _ _ h k => steps_pos _ h k⟩

def correction (B : Plan) (E : Entry) (F : Family) : ℤ :=
  E.offset + start B.schedule E.height - Term.floorSum F E.hi B.terms

def price (B : Plan) (E : Entry) (F : Family) :=
  charge E B.schedule (.face {0} (B.correction E F) :: B.terms)

theorem rows (B : Plan) (E : Entry) (F : Family) (light : Letters)
    (hf : ({0} : Letters) ∈ F) : (E.interval F light (B.price E F)).Rows := by
  apply Charge.rows light (B.sound _)
  simp only [Term.floorSum,List.map_cons,List.sum_cons,Term.lower,hf,↓reduceIte,correction]
  omega

end Plan
end Wilf.Six.Charge
