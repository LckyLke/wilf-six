module

public import Wilf.Six.Intervals

/-!
Length at most three. The two uses of the sumset estimate are isolated
in one finite statement for cyclic groups of order 41 through 56.
The count of triples outside this window is independent of the modulus.
-/

@[expose] public section
open Finset
namespace Wilf.Six
open R29 NumSgp

def triples : Finset (Fin 6 × Fin 6 × Fin 6) :=
  univ.filter (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2)

set_option maxHeartbeats 2000000 in
theorem card_triples : triples.card = 56 := by decide +kernel

def tripleSums {m : ℕ} (f : Fin 6 → ZMod m) :=
  triples.image (fun t => f t.1 + f t.2.1 + f t.2.2)

theorem tripleSums_bound {m : ℕ} (f : Fin 6 → ZMod m) : #(tripleSums f) ≤ 56 :=
  card_image_le.trans_eq card_triples

theorem mem_tripleSums {m : ℕ} (f : Fin 6 → ZMod m) (x y z : Fin 6) :
    f x + f y + f z ∈ tripleSums f := by
  have aux (i j k : Fin 6) (hi : i ≤ j) (hj : j ≤ k)
      (he : f i + f j + f k = f x + f y + f z) : f x + f y + f z ∈ tripleSums f :=
    mem_image.mpr ⟨(i,j,k),mem_filter.mpr ⟨mem_univ _,hi,hj⟩,he⟩
  rcases le_total x y with h|h
  · rcases le_total y z with h'|h'
    · exact aux x y z h h' rfl
    rcases le_total x z with h''|h''
    · exact aux x z y h'' h' (by ac_rfl)
    · exact aux z x y h'' h (by ac_rfl)
  · rcases le_total x z with h'|h'
    · exact aux y x z h h' (by ac_rfl)
    rcases le_total y z with h''|h''
    · exact aux y z x h'' h' (by ac_rfl)
    · exact aux z y x h'' h (by ac_rfl)

/-- The residual finite sumset statement. -/
def ShortCheck : Prop :=
  ∀ (m : ℕ), 41 ≤ m → m ≤ 56 → ∀ f : Fin 6 → ZMod m, Function.Injective f →
    #(tripleSums f) < m ∧ #(tripleSums f) ≤ 48

variable {A : Stair5} {S : NumSgp} {σ : Dir ≃ S.Gen} {u : V5}

def asLetter : Fin 6 → V5 := Fin.cases 0 unit

theorem asLetter_inj : Function.Injective asLetter := by
  intro i j
  induction i using Fin.cases <;> induction j using Fin.cases
  · exact fun _ => rfl
  · intro h
    simpa [asLetter] using congrArg len h
  · intro h
    simpa [asLetter] using congrArg len h
  · intro h
    simp only [asLetter,Fin.cases_succ] at h
    exact congrArg Fin.succ (unit_inj h)

theorem asLetter_mem (A : Stair5) (i : Fin 6) : asLetter i ∈ A.T := by
  induction i using Fin.cases
  · exact A.zero
  · exact (mem_erase.mp (unit_mem A _)).2

noncomputable def residues (σ : Dir ≃ S.Gen) (i : Fin 6) := res σ (asLetter i)

theorem res_inj (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u)) :
    Set.InjOn (res σ) A.T := fun _ hu _ hv he =>
  score_injective σ (le_antisymm (minimal hA hu he) (minimal hA hv he.symm))

theorem residues_inj (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u)) :
    Function.Injective (residues σ) := fun i j he =>
  asLetter_inj (res_inj hA (asLetter_mem A i) (asLetter_mem A j) he)

theorem peel {k : ℕ} (hl : len u ≤ k+1) (σ : Dir ≃ S.Gen) :
    ∃ (v : V5) (i : Fin 6), len v ≤ k ∧ res σ u = res σ v + residues σ i := by
  have hz : res σ 0 = 0 := by simp [res,val_upN,StairN.wt]
  by_cases hu : u = 0
  · exact ⟨0,0,by simp,by simp [hu,residues,asLetter,hz]⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  change u i ≠ 0 at hi
  let v := Function.update u i (u i-1)
  have he : addLetter v i = u := by
    funext j
    by_cases hj : j = i
    · simp [hj,v,addLetter]
      omega
    · simp [hj,v,addLetter]
  have hs : residues σ (Fin.succ i) = ((σ i).val : ZMod S.mult) := by
    change res σ (addLetter 0 i) = _
    rw [res_step,hz,zero_add]
  rw [← he,len_add] at hl
  exact ⟨v,Fin.succ i,by omega,by rw [← he,res_step,hs]⟩

theorem short_residue (σ : Dir ≃ S.Gen) (hl : len u ≤ 3) :
    res σ u ∈ tripleSums (residues σ) := by
  obtain ⟨v,i,hv,he⟩ := peel hl σ
  obtain ⟨w,j,hw,he'⟩ := peel hv σ
  obtain ⟨t,k,ht,he''⟩ := peel hw σ
  have hz : t = 0 := by
    by_contra hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have hl : t i ≤ len t := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    change t i ≠ 0 at hi
    omega
  have hr : res σ 0 = 0 := by simp [res,val_upN,StairN.wt]
  rw [he,he',he'',hz,hr,zero_add]
  exact mem_tripleSums _ k j i

def shortWords (A : Stair5) := A.T.filter (fun u => len u ≤ 3)

theorem short_card (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u)) :
    #(shortWords A) ≤ #(tripleSums (residues σ)) := by
  have hh : Set.InjOn (res σ) (shortWords A) :=
    fun _ hu _ hv => res_inj hA (mem_filter.mp hu).1 (mem_filter.mp hv).1
  rw [← card_image_of_injOn hh]
  exact card_le_card (image_subset_iff.mpr fun _ hu => short_residue σ (mem_filter.mp hu).2)

theorem short_large (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u)) (hm : 57 ≤ S.mult) :
    ∃ u ∈ A.T, 4 ≤ len u := by
  by_contra! h
  have he : shortWords A = A.T := filter_true_of_mem fun u h' => Nat.le_of_lt_succ (h u h')
  have hh := (short_card hA).trans (tripleSums_bound _)
  rw [he,stairN_card hA] at hh
  omega

theorem ShortCheck.exclude (h : ShortCheck) : ShortExclusion := by
  intro S σ A hA hm hl
  by_cases hu : S.mult ≤ 56
  · have hh := (short_card hA).trans_lt (h _ hm hu _ (residues_inj hA)).1
    have he : shortWords A = A.T := filter_true_of_mem hl
    rw [he,stairN_card hA] at hh
    exact (lt_irrefl _ hh)
  obtain ⟨u,hv,hh⟩ := short_large hA (by omega)
  exact (by have := hl u hv; omega)

theorem ShortCheck.row (h : ShortCheck)
    (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u)) (hu : S.mult ≤ 56) :
    #((pts A).filter (fun u => len u ≤ 3)) ≤ 47 := by
  have hb : #(shortWords A) ≤ 48 := by
    by_cases hm : S.mult ≤ 48
    · exact (card_filter_le _ _).trans ((stairN_card hA).le.trans hm)
    exact (short_card hA).trans (h _ (by omega) hu _ (residues_inj hA)).2
  have hz : (0 : V5) ∈ shortWords A := mem_filter.mpr ⟨A.zero,by simp⟩
  have he : (pts A).filter (fun u => len u ≤ 3) = (shortWords A).erase 0 := by
    ext v
    simp [pts,shortWords,and_assoc]
  rw [he,card_erase_of_mem hz]
  omega

end Wilf.Six
