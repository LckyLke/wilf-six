module

public import Wilf.Six.Graph
public import Wilf.Six.PairFewPlan
public import Wilf.Six.PairTwoPlan
public import Wilf.Six.PairManyPlan

@[expose] public section
open Finset
namespace Wilf.Six
open R29 NumSgp

/-- All multiplicities above the range of the three-times-dimension theorem,
    for staircases with at most two distinct letters in each word. -/
theorem of_pairs {A : Stair5} {S : NumSgp} {σ : Dir ≃ S.Gen}
    (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (hm : 19 ≤ S.mult) (h : Bounded A 2) : S.WilfIneq := by
  rcases lt_trichotomy #(vertices A 0) 2 with hf | ht | hm'
  · refine apply_plan hA (by omega) pairFew_checked rfl h ?_
      (pairFew.margin_mono (by decide +kernel) hm pairFew_margin)
    rw [graph_total A pairFew 0 (-30250000000) (fun _ _ _ => rfl)]
    change (-30250000000 : ℤ) ≤ _
    omega
  · have hh := degree_two A ht
    refine apply_plan hA (by omega) pairTwo_checked rfl h ?_
      (pairTwo.margin_mono (by decide +kernel) hm pairTwo_margin)
    rw [graph_total A pairTwo 2 20167910448 (fun _ _ _ => rfl)]
    change (20167910448 : ℤ) ≤ _
    omega
  · refine apply_plan hA (by omega) pairMany_checked rfl h ?_
      (pairMany.margin_mono (by decide +kernel) hm pairMany_margin)
    rw [graph_total A pairMany 0 16622533311 (fun _ _ _ => rfl)]
    change (49867599933 : ℤ) ≤ _
    omega

end Wilf.Six
