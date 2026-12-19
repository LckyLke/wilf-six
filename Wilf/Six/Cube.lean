module

public import Wilf.Six.Face
public import Wilf.Six.Support5Plan

@[expose] public section
open Finset
namespace Wilf.Six
open R29 NumSgp

private def amount (s : ℕ) : ℤ :=
  if s = 2 then 14928388835 else if s = 3 then 107868888331 else
    if s = 4 then 44576312616 else 0

theorem cube_total {A : Stair5} (hf : (1 : V5) ∈ A.T) :
    support5.target ≤ ∑ u ∈ pts A, support5.graph (profile A u) := by
  have hy : (univ : Finset Dir).card = 5 := by simp
  have he : indicator univ ∈ A.T := by
    have hu : indicator univ = (1 : V5) := by ext; simp [indicator]
    rwa [hu]
  refine face_total hy he amount rfl (fun i => ?_) (fun s h r => ?_) ?_
  · unfold amount
    split_ifs <;> norm_num
  · have hb : support5.bonus s h r =
        if r = 0 ∧ 5-s ≤ h then amount s else 0 := rfl
    simp [hb]
  · norm_num [sum_range_succ,amount,Nat.choose,show support5.target = 1450854334740 by rfl]

end Wilf.Six
