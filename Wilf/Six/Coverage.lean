module

public import Wilf.Six.Local

/-!
Interface for the remaining proof obligations. A witness has to give
row bounds, the pointwise comparison on the chosen staircase, and a
strict integer comparison. No external verifier is trusted here.
-/

@[expose] public section
open Finset
namespace Wilf.Six
open R29 NumSgp

structure Comparison (S : NumSgp) (σ : Dir ≃ S.Gen) (A : Stair5) (p : ℕ) where
  height : ℕ
  scale : ℤ
  tangent : ℕ → ℤ
  stop : ℕ
  rows : Finset ℕ
  row : ℕ → V5 → ℤ
  rhs : ℕ → ℤ
  price : ℕ → ℤ
  validRows : ∀ i ∈ rows, price i * rhs i ≤ ∑ u ∈ pts A, price i * row i u
  localTest : ∀ u ∈ pts A, (∑ i ∈ rows, price i * row i u) ≤
    localCost A scale tangent stop (lower σ p height A) u
  positive : 0 < scale^2 - 4*S.mult*scale^2 -
    S.mult*(∑ j ∈ Ico 1 stop, tangent j ^ 2) + ∑ i ∈ rows, price i * rhs i

/-- Only staircases in the indicated multiplicity range, with all word lengths
    plus extension heights within the proved bounds, need comparison witnesses. -/
def Covered (p a b : ℕ) : Prop :=
  ∀ (S : NumSgp) (σ : Dir ≃ S.Gen) (A : Stair5),
    (∀ u, u ∈ A.T ↔ S.Can (upN σ u)) →
    a ≤ S.mult → S.mult ≤ b → 2*S.mult < S.cond →
    Bounded A p → ¬ Bounded A (p-1) →
    (∀ u ∈ pts A, len u + A.ht u ≤ capTable S.mult (suppSize u)) →
    Nonempty (Comparison S σ A p)

theorem Covered.implies_case {p a b : ℕ} (h : Covered p a b)
    (hp : 0 < p) (hp' : p ≤ 4) (hb : b ≤ 304) : RangeCase p a b := by
  intro S σ A hA hl hu hc hs hn
  by_contra hw
  have hm := hu.trans hb
  have h4 : Bounded A 4 := fun u he => (hs u he).trans hp'
  obtain ⟨C⟩ := h S σ A hA hl hu hc hs hn (fun _ hz => profile_cap hA hw hm h4 hz)
  exact hw (close_rows hA _ (fun _ hz => lower_valid hA hp C.height hz)
    C.scale C.tangent C.stop C.rows C.row C.rhs C.price C.validRows C.localTest C.positive)

/-- Sufficient condition for the unrestricted generating-set statement.
    The two coverage hypotheses are explicit. -/
theorem plain_of_coverage (h₃ : Covered 3 22 163) (h₄ : Covered 4 57 304) :
    StatementCheck.Plain 6 :=
  wilf_six_plain_iff_remaining.mpr
    ⟨h₃.implies_case (by decide) (by decide) (by decide),
     h₄.implies_case (by decide) (by decide) (by decide)⟩

end Wilf.Six
