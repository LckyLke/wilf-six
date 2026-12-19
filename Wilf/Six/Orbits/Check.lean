module

public import Wilf.Six.Orbits.Data

/-! Kernel checks of the permutation table and the traversal. -/

@[expose] public section
open Finset
namespace Wilf.Six.Orbits

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

theorem action_check : Sumset.loop 0 120 (fun t => validAction (action t)) = true := by
  decide +kernel

def representatives := (range 256).filter (fun k => target k ≠ 0)

theorem representatives_card : representatives.card = 145 := by decide +kernel

private theorem combine {i v n : ℕ}
    (h₀ : walk verified (i+1) v n = true)
    (h₁ : walk verified (i+1) (v ||| 2^i) n = true) :
    walk verified i v (n+1) = true := by
  simp only [walk,h₀,h₁,Bool.or_true,Bool.and_self]

private theorem take {i v n : ℕ} (h : forced i = true)
    (h₁ : walk verified (i+1) (v ||| 2^i) n = true) :
    walk verified i v (n+1) = true := by
  simp only [walk,h,h₁,Bool.or_true,Bool.true_or,Bool.and_self]

/- Split at mask 7 to keep the memory used by each reduction bounded. -/
private theorem block22 : walk verified 7 22 25 = true := by decide +kernel
private theorem block86 : walk verified 7 86 25 = true := by decide +kernel
private theorem block54 : walk verified 7 54 25 = true := by decide +kernel
private theorem block118 : walk verified 7 118 25 = true := by decide +kernel
private theorem block30 : walk verified 7 30 25 = true := by decide +kernel
private theorem block94 : walk verified 7 94 25 = true := by decide +kernel
private theorem block62 : walk verified 7 62 25 = true := by decide +kernel
private theorem block126 : walk verified 7 126 25 = true := by decide +kernel

theorem walk_check : walk verified 0 0 32 = true := by
  have h : walk verified 1 0 31 = true := by
    refine take (by decide) (take (by decide) (combine ?_ ?_))
    · exact take (by decide) (combine (combine block22 block86) (combine block54 block118))
    · exact take (by decide) (combine (combine block30 block94) (combine block62 block126))
  rw [walk]
  rw [show 0 + 1 = 1 from rfl, h, show forbidden 0 = true from rfl]
  simp

end Wilf.Six.Orbits
