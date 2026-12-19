module

public import Wilf.Six.Low
public import Wilf.Six.Pair
public import Wilf.Six.Quantitative
public import Wilf.Six.Support3Plan
public import Wilf.Six.Statement
public import Wilf.WilfFiveAll

/-!
The unrestricted statement is equivalent to two remaining ranges.
The proofs for smaller embedding dimensions enter only in the final equivalence.
-/

@[expose] public section

namespace Wilf.Six
open R29 NumSgp

theorem of_three {A : Stair5} {S : NumSgp} {σ : Dir ≃ S.Gen}
    (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (hm : 164 ≤ S.mult) (h : Bounded A 3) : S.WilfIneq :=
  apply_plan hA (by omega) support3_checked rfl h
    (zero_graph A rfl (fun _ _ _ => rfl))
    (support3.margin_mono (by decide +kernel) hm support3_margin)

/-- A case of the remaining problem indexed by the maximum support size
    and the interval for the multiplicity. -/
def RangeCase (p a b : ℕ) : Prop :=
  ∀ (S : NumSgp) (σ : Dir ≃ S.Gen) (A : Stair5),
    (∀ u, u ∈ A.T ↔ S.Can (upN σ u)) →
    a ≤ S.mult → S.mult ≤ b → 2*S.mult < S.cond →
    Bounded A p → ¬ Bounded A (p-1) → S.WilfIneq

def Remaining : Prop := RangeCase 3 22 163 ∧ RangeCase 4 57 304

end Wilf.Six

namespace Wilf.NumSgp
open Six

theorem wilf_six_base (S : NumSgp) (he : S.embDim = 6) (hm : S.mult ≤ 18) :
    S.WilfIneq := by
  apply S.wilf_of_mult_le_three_mul
  omega

theorem wilf_six_small (S : NumSgp) (he : S.embDim = 6) (hm : S.mult ≤ 21) :
    S.WilfIneq := by
  by_cases hb : S.mult ≤ 18
  · exact S.wilf_six_base he hb
  obtain ⟨σ⟩ := exists_equiv (n := 5) he
  obtain ⟨A,hA,_⟩ := exists_stairN σ
  by_cases h4 : Bounded A 4
  · by_cases h3 : Bounded A 3
    · by_cases h2 : Bounded A 2
      · exact of_pairs hA (by omega) h2
      exact three_low hA (by omega) hm h3 h2
    exact four_low hA (by omega) (by omega) h4 h3
  exact (of_full hA (by omega) (full_of_unbounded h4)).1

/-- A quantitative estimate valid in embedding dimension six for m ≥ 305. -/
theorem wilf_six_bound (S : NumSgp) (he : S.embDim = 6) (hm : 305 ≤ S.mult) :
    S.WilfIneq ∧ S.mult + 103*S.cond ≤ 618*S.left.card + 308 := by
  obtain ⟨σ⟩ := exists_equiv (n := 5) he
  obtain ⟨A,hA,_⟩ := exists_stairN σ
  by_cases hs : Bounded A 4
  · obtain ⟨hw,hb⟩ := of_four hA hm hs
    refine ⟨hw,?_⟩
    rw [WilfIneq,he] at hw
    omega
  · obtain ⟨hw,hb⟩ := of_full hA (by omega) (full_of_unbounded hs)
    exact ⟨hw,by omega⟩

theorem wilf_six_large (S : NumSgp) (he : S.embDim = 6) (hm : 305 ≤ S.mult) :
    S.WilfIneq := (S.wilf_six_bound he hm).1

theorem wilf_six_strict (S : NumSgp) (he : S.embDim = 6) (hm : 309 ≤ S.mult) :
    S.cond < S.embDim * S.left.card := by
  have := (S.wilf_six_bound he (by omega)).2
  rw [he]
  omega

theorem wilf_six_of_remaining (S : NumSgp) (he : S.embDim = 6) (hr : Remaining) :
    S.WilfIneq := by
  by_cases hm : S.mult ≤ 21
  · exact S.wilf_six_small he hm
  by_cases hc : S.cond ≤ 2*S.mult
  · exact S.wilf_of_cond_le_two_mult hc
  by_cases hb : 305 ≤ S.mult
  · exact S.wilf_six_large he hb
  obtain ⟨σ⟩ := exists_equiv (n := 5) he
  obtain ⟨A,hA,_⟩ := exists_stairN σ
  by_cases h4 : Bounded A 4
  · by_cases h3 : Bounded A 3
    · by_cases h2 : Bounded A 2
      · exact of_pairs hA (by omega) h2
      by_cases h : 164 ≤ S.mult
      · exact of_three hA h h3
      exact hr.1 S σ A hA (by omega) (by omega) (by omega) h3 h2
    by_cases h : S.mult ≤ 56
    · exact four_low hA (by omega) h h4 h3
    exact hr.2 S σ A hA (by omega) (by omega) (by omega) h4 h3
  exact (of_full hA (by omega) (full_of_unbounded h4)).1

end Wilf.NumSgp

namespace Wilf

/-- The intended unrestricted Palomar statement holds if and only if both
    remaining cases hold. -/
theorem wilf_six_plain_iff_remaining : StatementCheck.Plain 6 ↔ Six.Remaining := by
  rw [StatementCheck.plain_six_iff]
  constructor
  · intro H
    constructor <;> intro S σ A _ _ _ _ _ _ <;> exact H S (NumSgp.card_gen_eq σ).le
  · intro h S he
    rcases Nat.eq_or_lt_of_le he with he | he
    · exact S.wilf_six_of_remaining he h
    exact S.wilf_le_five (by omega)

end Wilf
