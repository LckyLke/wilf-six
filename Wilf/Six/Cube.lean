module

public import Wilf.Six.Support
public import Wilf.Six.Support5Plan

@[expose] public section
open Finset
namespace Wilf.Six
open R29 NumSgp

private def amount (s : ℕ) : ℤ :=
  if s = 2 then 14928388835 else if s = 3 then 107868888331 else
    if s = 4 then 44576312616 else 0

private theorem cube_sum :
    ∑ X ∈ (univ : Finset Dir).powerset, amount X.card = support5.target := by
  rw [sum_powerset_apply_card,card_univ,Fintype.card_fin]
  norm_num [sum_range_succ,amount,Nat.choose,show support5.target = 1450854334740 by rfl]

theorem cube_total {A : Stair5} (hf : (1 : V5) ∈ A.T) :
    support5.target ≤ ∑ u ∈ pts A, support5.graph (profile A u) := by
  let F := (univ : Finset Dir).powerset.erase ∅
  have he : ∅ ∈ (univ : Finset Dir).powerset := mem_powerset.mpr (empty_subset _)
  have hh {X : Finset Dir} (hx : X ∈ F) : 0 < X.card :=
    card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hx).1)
  have sub : F.image indicator ⊆ pts A := by
    exact image_subset_iff.mpr fun _ h => (indicator_profile hf (hh h)).1
  have eq : ∑ X ∈ F, amount X.card = support5.target := by
    have hc := cube_sum
    rw [← sum_erase_add _ _ he,card_empty,show amount 0 = 0 by rfl,add_zero] at hc
    exact hc
  rw [← eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (f :=
    fun u => support5.graph (profile A u)) ?_)
  · rw [sum_image indicator_inj.injOn]
    refine sum_le_sum fun X hX => ?_
    obtain ⟨_,hr,hl⟩ := indicator_profile hf (hh hX)
    rw [Plan.graph]
    simp only [profile,indicator_card,indicator_len,↓reduceIte]
    change amount X.card ≤ if (out A (indicator X)).card = 0 ∧
        5-X.card ≤ cap A (indicator X) then amount X.card else 0
    rw [ite_eq_left ⟨hr,hl⟩]
  · intro u _ _
    have hb (s h r : ℕ) : support5.bonus s h r =
        if r = 0 ∧ 5-s ≤ h then amount s else 0 := rfl
    simp only [Plan.graph,hb,amount]
    split_ifs <;> norm_num

end Wilf.Six
