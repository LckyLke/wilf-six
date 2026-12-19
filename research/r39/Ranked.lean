module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Tactic.Linarith

@[expose] public section

open Finset

namespace Wilf.R39

variable {G I L : Type*} [AddCommGroup G] [Fintype G] [DecidableEq I]
  [AddCommGroup L] [LinearOrder L] [IsOrderedAddMonoid L]

/-- We record any chosen directions. The missing extensions are exactly
    those strictly improved by replacing a word by its normal form. -/
def missing (V : Finset I) (p : I → G) (c : I → L) (w : G → L) (x : G) : Finset I :=
  V.filter fun i => w (x + p i) < w x + c i

/-- Count the chosen marks whose budget for earlier directions is below a.
    The eligibility hypotheses allow arbitrary steps with reduced signed marks. -/
theorem ranked (V : Finset I) (p : I → G) (c : I → L) (w : G → L)
    (good : G → I → Prop) [DecidableRel' : ∀ y i, Decidable (good y i)]
    (a : ℕ)
    (hmin : ∀ x i, i ∈ V → w (x + p i) ≤ w x + c i)
    (hmiss : ∀ x i, i ∈ V → good (x + p i) i → w (x + p i) < w x + c i)
    (hsep : ∀ x i j, i ∈ V → j ∈ V → good (x + p i) i → good (x + p j) j →
      w (x + p i) - c i = w (x + p j) - c j → i = j) :
    (∑ y : G, #(V.filter fun i => good y i ∧ #((missing V p c w y).erase i) < a)) ≤
      ∑ x : G, min a #(missing V p c w x) := by
  classical
  let R (y : G) (i : I) := good y i ∧ #((missing V p c w y).erase i) < a
  have reindex : (∑ y : G, #(V.filter (R y))) =
      ∑ x : G, #(V.filter fun i => R (x + p i) i) := by
    simp only [card_filter]
    rw [sum_comm, sum_comm (s := univ) (t := V)]
    refine sum_congr rfl fun i _ => ?_
    exact (Equiv.sum_comp (Equiv.addRight (p i)) (fun y => if R y i then 1 else 0)).symm
  change (∑ y : G, #(V.filter (R y))) ≤ _
  rw [reindex]
  refine sum_le_sum fun x _ => ?_
  let B := V.filter fun i => R (x + p i) i
  have hm (i) (hi : i ∈ B) :
      i ∈ V ∧ good (x + p i) i ∧ #((missing V p c w (x+p i)).erase i) < a :=
    mem_filter.mp hi
  refine le_min ?_ (card_le_card fun i hi => ?_)
  · change #B ≤ a
    rcases B.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨j,hj,hmax⟩ := B.exists_max_image (fun i => w (x + p i) - c i) h
    obtain ⟨hv,hg,ha⟩ := hm j hj
    have hs : B.erase j ⊆ (missing V p c w (x+p j)).erase j := by
      intro i hi
      obtain ⟨hne,hb⟩ := mem_erase.mp hi
      obtain ⟨hu,hf,_⟩ := hm i hb
      refine mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hu,?_⟩⟩
      have ht : w (x + p i) - c i < w (x + p j) - c j :=
        lt_of_le_of_ne (hmax _ hb) (fun he => hne (hsep x i j hu hv hf hg he))
      rw [add_right_comm x]
      exact lt_of_le_of_lt (hmin _ j hv) (sub_lt_sub_iff.mp ht)
    have hlt := lt_of_le_of_lt (card_le_card hs) ha
    rw [card_erase_of_mem hj] at hlt
    omega
  · obtain ⟨hu,hf,_⟩ := hm i hi
    exact mem_filter.mpr ⟨hu,hmiss x i hu hf⟩

end Wilf.R39
#print axioms Wilf.R39.ranked
