module

public import Wilf.Six.Assembly

/-!
For a bound on the number of distinct letters, a word attaining the
bound can only be extended in directions it already contains.
A word with all five letters forces every squarefree word into the staircase.
-/

@[expose] public section
open Finset
namespace Wilf.Six
open R29 NumSgp

variable {A : Stair5} {S : NumSgp} {σ : Dir ≃ S.Gen}

def Bounded (A : Stair5) (k : ℕ) : Prop := ∀ u ∈ A.T, suppSize u ≤ k

theorem admissible {u : V5} {k : ℕ} (hk : Bounded A k) (hu : u ∈ A.T) :
    allowed k (suppSize u) (cap A u) (len u) (out A u).card = true := by
  simp only [allowed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    bne_iff_ne,decide_eq_true_eq]
  refine Or.inr ⟨hk _ hu, or_iff_not_imp_left.mpr fun h => ?_⟩
  have he : out A u = univ \ supp u := by
    refine Subset.antisymm (out_sub A u) ?_
    intro i hi
    have hz : u i = 0 := by simpa using hi
    refine mem_out.mpr ⟨fun hv => ?_, hz⟩
    have hh := hk _ hv
    rw [size_add,ite_eq_right (by omega : ¬0 < u i)] at hh
    omega
  rw [he,card_sdiff_of_subset (subset_univ _),size_supp,card_univ,Fintype.card_fin]

theorem Plan.margin_mono (C : Plan) (hz : 0 ≤ C.mass) {a b : ℕ} (hab : a ≤ b)
    (ha : C.Margin a) : C.Margin b := by
  have he : (a : ℤ) - 1 ≤ (b : ℤ) - 1 := by omega
  unfold Plan.Margin Plan.rhs at *
  linarith only [ha, mul_le_mul_of_nonneg_right he hz]

theorem apply_plan (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (hm : 16 ≤ S.mult) {C : Plan} (ck : checked C = true)
    (hl : C.L 0 = 0) (hk : Bounded A C.kind)
    (hg : C.target ≤ ∑ u ∈ pts A, C.graph (profile A u))
    (hc : C.Margin S.mult) : S.WilfIneq := by
  refine integer_bound hA hm (supply A (p := fun i => (σ i).val) ?_
    (rank_bound hA 2 (by decide)) C hl hg ?_ ?_)
  · rw [stairN_card hA]
    exact stairN_tile hA
  · intro u hu
    exact valid ck hu (admissible hk (mem_erase.mp hu).2)
  · rwa [stairN_card hA]

theorem zero_graph (A : Stair5) {C : Plan} (ht : C.target = 0)
    (hz : ∀ s h r, C.bonus s h r = 0) :
    C.target ≤ ∑ u ∈ pts A, C.graph (profile A u) := by
  simp [Plan.graph,ht,hz]

def indicator (X : Finset Dir) : V5 := fun i => if i ∈ X then 1 else 0

theorem indicator_supp (X : Finset Dir) : supp (indicator X) = X := by
  ext i
  by_cases hi : i ∈ X <;> simp [indicator,hi]

theorem indicator_card (X : Finset Dir) : suppSize (indicator X) = X.card := by
  rw [← size_supp,indicator_supp]

theorem indicator_len (X : Finset Dir) : len (indicator X) = X.card := by
  simp [len,indicator]

theorem indicator_inj : Function.Injective indicator := by
  intro X Y e
  rw [← indicator_supp X,e,indicator_supp]

theorem full_of_unbounded (h : ¬Bounded A 4) : (1 : V5) ∈ A.T := by
  unfold Bounded at h
  push Not at h
  obtain ⟨u,hu,hs⟩ := h
  have he : supp u = univ := eq_univ_of_card (supp u) (by rw [size_supp,Fintype.card_fin]; have := size_le u; omega)
  exact A.down hu fun i => mem_supp.mp (by rw [he]; exact mem_univ i)

theorem indicator_profile (hf : (1 : V5) ∈ A.T) {X : Finset Dir} (hx : 0 < X.card) :
    indicator X ∈ pts A ∧ (out A (indicator X)).card = 0 ∧
    5-X.card ≤ cap A (indicator X) := by
  have hle : indicator X ≤ (1 : V5) := by intro i; by_cases hi : i ∈ X <;> simp [indicator,hi]
  have hv := A.down hf hle
  have hn : indicator X ≠ 0 := by
    intro he
    have := indicator_card X
    rw [he,size_zero] at this
    omega
  refine ⟨mem_erase.mpr ⟨hn,hv⟩,card_eq_zero.mpr ?_,?_⟩
  · refine eq_empty_of_forall_notMem fun i hi => ?_
    obtain ⟨hm,hz⟩ := mem_out.mp hi
    refine hm (A.down hf fun j => ?_)
    by_cases hj : j = i
    · simp [hj,addLetter,hz]
    · simpa only [addLetter,Function.update_of_ne hj] using hle j
  · have hh := A.le_ht hf hle
    rw [sum_tsub_distrib univ (fun i _ => hle i)] at hh
    have hs : ∑ i, (1 : V5) i = 5 := by simp
    rw [hs,show (∑ i, indicator X i) = X.card from indicator_len X] at hh
    unfold cap
    omega

end Wilf.Six
