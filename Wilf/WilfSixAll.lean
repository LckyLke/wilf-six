module

public import Wilf.Six.Charge.Complete

/-! Wilf's inequality for embedding dimension at most six. The checked
records and every numerical comparison are internal to the library. -/

@[expose] public section

namespace Wilf

/-- Wilf's inequality for a numerical semigroup of embedding dimension at most six. -/
theorem NumSgp.wilf_le_six (S : NumSgp) (he : S.embDim ≤ 6) : S.WilfIneq :=
  StatementCheck.plain_six_iff.mp Six.Charge.Grid.certified S he

/-- In particular, if the embedding dimension is exactly six, then
the conductor is at most six times the number of elements below it. -/
theorem NumSgp.wilf_six (S : NumSgp) (he : S.embDim = 6) :
    S.cond ≤ 6 * S.left.card := by
  simpa only [NumSgp.WilfIneq,he] using S.wilf_le_six he.le

open Classical in
/-- An independent statement in Mathlib vocabulary. The generating set
may contain redundant elements. The coefficient is its actual cardinality. -/
theorem wilf_six_plain (A : Finset ℕ) (hA : A.card ≤ 6)
    (hfin : ((AddSubmonoid.closure (A : Set ℕ) : Set ℕ)ᶜ).Finite) (c : ℕ)
    (hc : IsLeast {c : ℕ | ∀ n, c ≤ n → n ∈ AddSubmonoid.closure (A : Set ℕ)} c) :
    c ≤ A.card * ((Finset.range c).filter fun x => x ∈ AddSubmonoid.closure (A : Set ℕ)).card :=
  Six.Charge.Grid.certified A hA hfin c hc

end Wilf
