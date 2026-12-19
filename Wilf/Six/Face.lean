module

public import Wilf.Six.Support

/-! All nonempty subsets of the support of a word give distinct words.
Their lengths, available directions and remaining heights are bounded
using only the original support. -/

@[expose] public section
open Finset
namespace Wilf.Six
open R29

variable {A : Stair5}

theorem face_exists {p : ℕ} (h : ¬Bounded A p) (h' : Bounded A (p+1)) :
    ∃ Y : Finset Dir, Y.card = p+1 ∧ indicator Y ∈ A.T := by
  unfold Bounded at h
  push Not at h
  obtain ⟨v,hv,hs⟩ := h
  have hh := h' _ hv
  refine ⟨supp v, by rw [size_supp]; omega, A.down hv ?_⟩
  intro i
  simp only [indicator,mem_supp]
  split <;> omega

theorem face_profile {X Y : Finset Dir} (hf : indicator Y ∈ A.T) (hx : 0 < X.card)
    (hxy : X ⊆ Y) :
    indicator X ∈ pts A ∧ (out A (indicator X)).card ≤ 5-Y.card ∧
    Y.card-X.card ≤ cap A (indicator X) := by
  have hy : Y.card ≤ 5 := by simpa using card_le_univ Y
  have hle : indicator X ≤ indicator Y := by
    intro i
    simp only [indicator]
    split_ifs with h h' <;> first | exact (h' (hxy h)).elim | omega
  have hn : indicator X ≠ 0 := by
    intro he
    have := indicator_card X
    rw [he,size_zero] at this
    omega
  refine ⟨mem_erase.mpr ⟨hn,A.down hf hle⟩,?_,?_⟩
  · have sub : out A (indicator X) ⊆ univ \ Y := by
      intro i hi
      obtain ⟨hm,hz⟩ := mem_out.mp hi
      refine mem_sdiff.mpr ⟨mem_univ _,fun hiY => hm (A.down hf fun j => ?_)⟩
      by_cases hj : j = i
      · rw [hj,addLetter,Function.update_self,hz]
        simp [indicator,hiY]
      · simpa only [addLetter,Function.update_of_ne hj] using hle j
    simpa [card_sdiff_of_subset (subset_univ Y)] using card_le_card sub
  · have hh := A.le_ht hf hle
    rw [sum_tsub_distrib univ (fun i _ => hle i)] at hh
    change len (indicator Y) - len (indicator X) ≤ _ at hh
    rw [indicator_len,indicator_len] at hh
    unfold cap
    omega

theorem face_total {C : Plan} {Y : Finset Dir} {p : ℕ}
    (hy : Y.card = p) (hf : indicator Y ∈ A.T)
    (f : ℕ → ℤ) (hz : f 0 = 0) (hn : ∀ i, 0 ≤ f i)
    (hb : ∀ s h r, C.bonus s h r = if r ≤ 5-p ∧ p-s ≤ h then f s else 0)
    (ht : (∑ i ∈ range (p+1), p.choose i • f i) = C.target) :
    C.target ≤ ∑ u ∈ pts A, C.graph (profile A u) := by
  let F := Y.powerset.erase ∅
  have he : ∅ ∈ Y.powerset := mem_powerset.mpr (empty_subset _)
  have hi {X : Finset Dir} (hx : X ∈ F) :=
    face_profile hf (card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hx).1))
      (mem_powerset.mp (mem_erase.mp hx).2)
  have sub : F.image indicator ⊆ pts A := image_subset_iff.mpr fun _ h => (hi h).1
  have eq : ∑ X ∈ F, f X.card = C.target := by
    have hc := sum_powerset_apply_card (x := Y) f
    rw [← sum_erase_add _ _ he,card_empty,hz,add_zero,hy,ht] at hc
    exact hc
  rw [← eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (f :=
    fun u => C.graph (profile A u)) ?_)
  · rw [sum_image indicator_inj.injOn]
    refine sum_le_sum fun X hX => ?_
    obtain ⟨_,hr,hl⟩ := hi hX
    rw [hy] at hr hl
    simp only [Plan.graph,profile,indicator_card,indicator_len,↓reduceIte,hb,hr,hl,and_self,
      le_refl]
  · intro u _ _
    simp only [Plan.graph,hb]
    split_ifs <;> first | apply hn | exact le_rfl

theorem Plan.margin_down (C : Plan) (hz : C.mass ≤ 0) {a b : ℕ} (hab : a ≤ b)
    (hb : C.Margin b) : C.Margin a := by
  have he : (a : ℤ) - 1 ≤ (b : ℤ) - 1 := by omega
  unfold Plan.Margin Plan.rhs at *
  linarith only [hb, mul_le_mul_of_nonpos_right he hz]

end Wilf.Six
