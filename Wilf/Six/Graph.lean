module

public import Wilf.Six.Support

/-! The complement of the graph of squarefree pairs on the five letters.
A vertex of degree zero can be extended in every other direction. -/

@[expose] public section
open Finset
namespace Wilf.Six
open R29

def unit (i : Dir) : V5 := Function.update 0 i 1

@[simp] theorem unit_supp (i : Dir) : supp (unit i) = {i} := by
  ext j
  by_cases hj : j = i <;> simp [unit,hj]

@[simp] theorem unit_len (i : Dir) : len (unit i) = 1 := by
  simpa [unit] using len_update (0 : V5) i 1

theorem unit_inj : Function.Injective unit := by
  intro i j h
  simpa using congrArg supp h

theorem unit_mem (A : Stair5) (i : Dir) : unit i ∈ pts A := by
  refine mem_erase.mpr ⟨?_,A.unit i⟩
  intro he
  simpa using congrArg len he

theorem one_letter {u : V5} (h : len u = 1) : ∃ i, u = unit i := by
  have hn : u ≠ 0 := by intro e; simp [e] at h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change u i ≠ 0 at hi
  have he := sum_erase_add univ u (mem_univ i)
  change _ + u i = len u at he
  refine ⟨i,?_⟩
  funext j
  by_cases hj : j = i
  · rw [hj,unit,Function.update_self]
    omega
  · rw [unit,Function.update_of_ne hj,Pi.zero_apply]
    have := single_le_sum (f := u) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hj,mem_univ j⟩)
    omega

def nbr (A : Stair5) (i : Dir) := out A (unit i)

theorem nbr_ne {A : Stair5} {i j : Dir} (h : j ∈ nbr A i) : j ≠ i := by
  have he := (mem_out.mp h).2
  rintro rfl
  simp [unit] at he

theorem nbr_symm {A : Stair5} {i j : Dir} (h : j ∈ nbr A i) : i ∈ nbr A j := by
  have hj := nbr_ne h
  have hi := hj.symm
  have he : addLetter (unit i) j = addLetter (unit j) i := by
    funext k
    by_cases hki : k = i
    · simp [addLetter,unit,hki,hi,hj]
    by_cases hkj : k = j <;> simp [addLetter,unit,hki,hkj,hi,hj]
  exact mem_out.mpr ⟨he ▸ (mem_out.mp h).1, by simp [unit,hi]⟩

def vertices (A : Stair5) (k : ℕ) := univ.filter (fun i => #(nbr A i) = k)

/-- If exactly two vertices are isolated, one of the other three has degree two. -/
theorem degree_two (A : Stair5) (h : #(vertices A 0) = 2) : 1 ≤ #(vertices A 2) := by
  let B := univ \ vertices A 0
  have hb : #B = 3 := by
    rw [show B = _ from rfl,card_sdiff_of_subset (subset_univ _),card_univ,
      Fintype.card_fin,h]
  have sub (i : Dir) : nbr A i ⊆ B.erase i := by
    intro j hj
    refine mem_erase.mpr ⟨nbr_ne hj,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
    exact fun e => (card_pos.mpr ⟨i,nbr_symm hj⟩).ne' (mem_filter.mp e).2
  have pos (i : Dir) (hi : i ∈ B) : (nbr A i).Nonempty := by
    apply card_pos.mp
    exact Nat.pos_of_ne_zero fun hh =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have two {i j k : Dir} (hi : i ∈ B) (hj : j ∈ nbr A i)
      (hk : k ∈ nbr A i) (hne : j ≠ k) : 1 ≤ #(vertices A 2) := by
    have hu := card_le_card (sub i)
    rw [card_erase_of_mem hi,hb] at hu
    have hl := one_lt_card.mpr ⟨j,hj,k,hk,hne⟩
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #B by omega)
  obtain ⟨j,hj⟩ := pos i hi
  obtain ⟨hne,hj'⟩ := mem_erase.mp (sub i hj)
  have h3 : #((B.erase i).erase j) = 1 := by
    rw [card_erase_of_mem (sub i hj),card_erase_of_mem hi,hb]
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < #((B.erase i).erase j) by omega)
  obtain ⟨hkj,hki'⟩ := mem_erase.mp hk
  obtain ⟨hki,hkb⟩ := mem_erase.mp hki'
  obtain ⟨l,hl⟩ := pos k hkb
  by_cases hli : l = i
  · subst l
    exact two hi (nbr_symm hl) hj hkj
  by_cases hlj : l = j
  · subst l
    exact two hj' (nbr_symm hl) (nbr_symm hj) hki
  have hl' : l ∈ (B.erase i).erase j :=
    mem_erase.mpr ⟨hlj,mem_erase.mpr ⟨hli,(mem_erase.mp (sub k hl)).2⟩⟩
  exact (nbr_ne hl (card_le_one.mp h3.le _ hl' _ hk)).elim

theorem graph_total (A : Stair5) (C : Plan) (k : ℕ) (b : ℤ)
    (hg : ∀ s h r, C.bonus s h r = if s = 1 ∧ r = k then b else 0) :
    (∑ u ∈ pts A, C.graph (profile A u)) = (#(vertices A k) : ℤ)*b := by
  let U := univ.image unit
  have sub : U ⊆ pts A := image_subset_iff.mpr fun i _ => unit_mem A i
  rw [← sum_subset sub (fun u hu hn => ?_),sum_image unit_inj.injOn]
  · have eq (i : Dir) : C.graph (profile A (unit i)) =
        if #(nbr A i) = k then b else 0 := by
      have hs : suppSize (unit i) = 1 := by rw [← size_supp,unit_supp,card_singleton]
      simp only [Plan.graph,profile,unit_len,hs,hg,↓reduceIte,true_and,nbr]
      rfl
    simp only [eq,← sum_filter,sum_const,nsmul_eq_mul,vertices]
  · by_cases h : len u = 1
    · obtain ⟨i,rfl⟩ := one_letter h
      exact (hn (mem_image_of_mem unit (mem_univ i))).elim
    simp only [Plan.graph,profile,hg]
    by_cases he : len u = suppSize u
    · simp [he,show suppSize u ≠ 1 by omega]
    · simp [he]

end Wilf.Six
