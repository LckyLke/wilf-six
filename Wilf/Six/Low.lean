module

public import Wilf.Six.Face
public import Wilf.Six.Low3Plan
public import Wilf.Six.Low4Plan

@[expose] public section
open Finset
namespace Wilf.Six
open R29 NumSgp

variable {A : Stair5} {S : NumSgp} {σ : Dir ≃ S.Gen}

theorem three_low (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (hm : 16 ≤ S.mult) (hm' : S.mult ≤ 21) (hs : Bounded A 3) (hn : ¬Bounded A 2) :
    S.WilfIneq := by
  obtain ⟨Y,hy,hf⟩ := face_exists hn hs
  refine apply_plan hA hm low3_checked rfl hs ?_
    (low3.margin_down (by decide +kernel) hm' low3_margin)
  let f (s : ℕ) : ℤ := if s = 1 then 128142857143 else if s = 2 then 108428571429 else 0
  refine face_total hy hf f rfl (fun i => ?_) (fun _ _ _ => rfl) ?_
  · unfold f
    split_ifs <;> norm_num
  · norm_num [sum_range_succ,f,Nat.choose,show low3.target = 709714285716 by rfl]

theorem four_low (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (hm : 16 ≤ S.mult) (hm' : S.mult ≤ 56) (hs : Bounded A 4) (hn : ¬Bounded A 3) :
    S.WilfIneq := by
  obtain ⟨Y,hy,hf⟩ := face_exists hn hs
  refine apply_plan hA hm low4_checked rfl hs ?_
    (low4.margin_down (by decide +kernel) hm' low4_margin)
  let f (s : ℕ) : ℤ := if s = 1 then 32657241294 else if s = 2 then 60370162916 else
    if s = 3 then 78837565106 else 0
  refine face_total hy hf f rfl (fun i => ?_) (fun _ _ _ => rfl) ?_
  · unfold f
    split_ifs <;> norm_num
  · norm_num [sum_range_succ,f,Nat.choose,show low4.target = 808200203096 by rfl]

end Wilf.Six
