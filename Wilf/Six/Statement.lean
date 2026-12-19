module

public import Wilf.Basic

/-!
For any k, the generating-set formulation of Wilf's inequality is equivalent
to the statement for semigroups of embedding dimension at most k.
The proof uses only the definitions and elementary facts in Wilf.Basic.
-/

@[expose] public section

namespace Wilf.StatementCheck

open Classical

def Plain (k : ℕ) : Prop :=
  ∀ (A : Finset ℕ), A.card ≤ k →
    ((AddSubmonoid.closure (A : Set ℕ) : Set ℕ)ᶜ).Finite →
    ∀ c : ℕ, IsLeast {c : ℕ | ∀ n, c ≤ n → n ∈ AddSubmonoid.closure (A : Set ℕ)} c →
      c ≤ A.card * ((Finset.range c).filter fun x => x ∈ AddSubmonoid.closure (A : Set ℕ)).card

theorem prims_generate (S : NumSgp) :
    AddSubmonoid.closure (S.prims : Set ℕ) = S.carrier := by
  apply le_antisymm
  · apply AddSubmonoid.closure_le.mpr
    intro x hx
    exact (S.mem_prims.mp hx).1
  · intro x hx
    change x ∈ S at hx
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      by_cases h : x = 0
      · subst x
        exact zero_mem _
      obtain ⟨p,y,hp,hy,hpy⟩ := S.exists_prim_add hx h
      have hyx : y < x := by have := hp.2.1; omega
      have h' : p ∈ AddSubmonoid.closure (S.prims : Set ℕ) :=
        AddSubmonoid.subset_closure (S.mem_prims.mpr hp)
      rw [← hpy]
      exact add_mem h' (ih y hyx hy)

theorem plain_iff (k : ℕ) :
    Plain k ↔ (∀ S : NumSgp, S.embDim ≤ k → S.WilfIneq) := by
  constructor
  · intro H S he
    have H' := H S.prims he
    rw [prims_generate] at H'
    exact H' S.cofinite S.cond
      ⟨fun _ h => S.mem_of_cond_le h, fun _ h => S.cond_le h⟩
  · intro H A hA hfin c hc
    let S : NumSgp := ⟨AddSubmonoid.closure (A : Set ℕ), hfin⟩
    have hcond : S.cond = c :=
      le_antisymm (S.cond_le hc.1) (hc.2 fun _ hn => S.mem_of_cond_le hn)
    have hsub : S.prims ⊆ A := fun _ hp =>
      S.prims_subset_of_closure (A := (A : Set ℕ)) rfl (S.mem_prims.mp hp)
    have he : S.embDim ≤ A.card := Finset.card_le_card hsub
    have hw : S.cond ≤ S.embDim * S.left.card := H S (he.trans hA)
    have hr := hw.trans (Nat.mul_le_mul_right _ he)
    rw [NumSgp.left, hcond] at hr
    exact hr

theorem plain_six_iff :
    Plain 6 ↔ (∀ S : NumSgp, S.embDim ≤ 6 → S.WilfIneq) :=
  plain_iff 6

end Wilf.StatementCheck
