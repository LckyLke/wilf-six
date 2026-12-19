module

public import Wilf.Six.Cuts
public import Wilf.Six.Coverage

/-!
The domain of the finite comparisons, before any symmetry reduction.
Every nonempty word of a putative counterexample gives a profile in
this domain. The length bound depends on the upper endpoint of the
multiplicity interval, so certificates on shorter intervals can use
correspondingly smaller domains.
-/

@[expose] public section
open Finset
namespace Wilf.Six
open R29 NumSgp

variable {A : Stair5} {S : NumSgp} {σ : Dir ≃ S.Gen} {u : V5}
  {p J upper : ℕ} {X Y : Finset Dir}

abbrev Family := Finset (Finset Dir)

def faces (A : Stair5) : Family := (pts A).image supp

theorem mem_faces : X ∈ faces A ↔ X.Nonempty ∧ indicator X ∈ A.T := by
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨hn,ht⟩ := mem_erase.mp hv
    refine ⟨card_pos.mp (size_pos hn), A.down ht (fun i => ?_)⟩
    simp only [indicator,mem_supp]
    split <;> omega
  · rintro ⟨hn,ht⟩
    refine mem_image.mpr ⟨indicator X,mem_erase.mpr ⟨?_,ht⟩,indicator_supp X⟩
    intro he
    have := indicator_card X
    rw [he,size_zero] at this
    exact (ne_of_gt (card_pos.mpr hn)) this.symm

structure FaceFamily (F : Family) (p : ℕ) : Prop where
  singles : ∀ i, {i} ∈ F
  nonempty : ∀ X ∈ F, X.Nonempty
  closed : ∀ X ∈ F, ∀ Y ⊆ X, Y.Nonempty → Y ∈ F
  bound : ∀ X ∈ F, X.card ≤ p
  top : ∃ X ∈ F, X.card = p

theorem face_family (hs : Bounded A p) (hn : ¬Bounded A (p-1)) :
    FaceFamily (faces A) p := by
  refine ⟨fun i => mem_image.mpr ⟨unit i,unit_mem A i,unit_supp i⟩,
    fun _ hx => (mem_faces.mp hx).1,?_,?_,?_⟩
  · intro X hX Y hY hn
    have h := face_profile (mem_faces.mp hX).2 (card_pos.mpr hn) hY
    exact mem_faces.mpr ⟨hn,(mem_erase.mp h.1).2⟩
  · intro X hX
    rw [← indicator_card X]
    exact hs _ (mem_faces.mp hX).2
  · unfold Bounded at hn
    push Not at hn
    obtain ⟨v,hv,hlt⟩ := hn
    have he := hs v hv
    have hn' : v ≠ 0 := by intro ee; rw [ee,size_zero] at hlt; omega
    exact ⟨supp v,mem_image.mpr ⟨v,mem_erase.mpr ⟨hn',hv⟩,rfl⟩,by rw [size_supp]; omega⟩

def links (F : Family) (X : Finset Dir) : Finset Dir :=
  (univ \ X).filter (fun i => insert i X ∈ F)

def fresh (A : Stair5) (u : V5) : Finset Dir :=
  (univ \ supp u) \ miss A u

theorem fresh_sub (A : Stair5) (u : V5) : fresh A u ⊆ links (faces A) (supp u) := by
  intro i hi
  obtain ⟨hs,hm⟩ := mem_sdiff.mp hi
  have he : addLetter u i ∈ A.T := not_not.mp (mt mem_miss.mpr hm)
  refine mem_filter.mpr ⟨hs,mem_image.mpr ⟨addLetter u i,
    mem_erase.mpr ⟨?_,he⟩,supp_add u i⟩⟩
  intro e
  have := len_add u i
  rw [e,len_zero] at this
  omega

theorem fresh_face (A : Stair5) (hl : len u = suppSize u) :
    fresh A u = links (faces A) (supp u) := by
  refine Subset.antisymm (fresh_sub A u) fun i hi => ?_
  obtain ⟨hs,he⟩ := mem_filter.mp hi
  have hn := (mem_sdiff.mp hs).2
  have hh : addLetter u i = indicator (insert i (supp u)) := by
    funext j
    by_cases hj : j = i
    · have h0 : u i = 0 := by simpa using hn
      simp [addLetter,hj,h0,indicator]
    · have h := congrFun (face_word u hl) j
      simpa [addLetter,hj,indicator] using h
  refine mem_sdiff.mpr ⟨hs,fun hm => mem_miss.mp hm ?_⟩
  rw [hh]
  exact (mem_faces.mp he).2

theorem missing_eq (A : Stair5) (u : V5) :
    inn A u ∪ ((univ \ supp u) \ fresh A u) = miss A u := by
  ext i
  simp only [mem_union,mem_sdiff,mem_univ,mem_inn,mem_miss,mem_supp,fresh]
  tauto

theorem fresh_card (A : Stair5) (u : V5) :
    (out A u).card = 5 - (supp u).card - (fresh A u).card := by
  have he : fresh A u = (univ \ supp u) \ out A u := by
    ext i
    simp only [mem_sdiff,mem_univ,fresh,mem_out,mem_miss,mem_supp]
    by_cases hz : u i = 0 <;> simp [hz,Nat.pos_of_ne_zero]
  have h := card_le_card (out_sub A u)
  rw [he,card_sdiff_of_subset (out_sub A u)]
  simp only [card_sdiff_of_subset (subset_univ (supp u)),card_univ,Fintype.card_fin] at h ⊢
  omega

theorem face_rise (hX : X ⊆ Y) (hy : Y ∈ faces A) :
    Y.card - X.card ≤ A.ht (indicator X) := by
  have he : indicator X ≤ indicator Y := by
    intro i
    simp only [indicator]
    split_ifs with h h' <;> first | exact (h' (hX h)).elim | omega
  have h := A.le_ht (mem_faces.mp hy).2 he
  rw [sum_tsub_distrib univ (fun i _ => he i)] at h
  change len (indicator Y) - len (indicator X) ≤ _ at h
  rwa [indicator_len,indicator_len] at h

def leastBig (B X : Finset Dir) (l : ℕ) :=
  if X ⊆ B then l else (X ∩ B).card

theorem leastBig_le (σ : Dir ≃ S.Gen) (p : ℕ) (u : V5) :
    leastBig (univ \ small σ p) (supp u) (len u) ≤ bigCount σ p u := by
  unfold leastBig bigCount
  split
  next h =>
    rw [← len_supp]
    exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)
  next =>
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (inter_subset_right (s₁ := supp u)) (f := u) (fun _ _ _ => Nat.zero_le _))
    simpa using sum_le_sum (s := supp u ∩ (univ \ small σ p)) (f := fun _ => 1)
      (g := u) (fun i hi => mem_supp.mp (mem_inter.mp hi).1)

/-- The arithmetic condition used to compute a length cutoff. The witness
    may exceed the truncated length plus height. -/
def Within (upper s n : ℕ) : Prop :=
  ∃ v, n ≤ v ∧ v < upper ∧
    (2 ≤ v → 6 * (2^s * (v-s+2)) * (v-2) < 4*upper*(v-1))

private theorem strict_cap {s v m : ℕ} (hm : 3 ≤ m) (hs : 1 ≤ s) (hs' : s ≤ 4)
    (hb : 2 ≤ v → 6 * (2^s * (v-s+2)) * (v-2) < 4*m*(v-1)) :
    v < m := by
  by_contra! h
  have hv : 3 ≤ v := hm.trans h
  have ha : 2*v ≤ 2^s * (v-s+2) := by
    interval_cases s <;> norm_num <;> omega
  have h1 := Nat.mul_le_mul_right (v-2) (Nat.mul_le_mul_left 6 ha)
  have h2 := Nat.mul_le_mul_right (v-1) (Nat.mul_le_mul_left 4 h)
  have hl := lt_of_le_of_lt h1 ((hb (by omega)).trans_le h2)
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hv
  rw [hx] at hl
  simp +arith at hl
  nlinarith only [hl,Nat.zero_le x,Nat.zero_le (x*x)]

/-- A profile retains the actual labels of all three sets. -/
structure Data5 where
  X : Finset Dir
  added : Finset Dir
  old : Finset Dir
  length : ℕ
  height : ℕ
  mass : ℕ

namespace Data5
def absent (D : Data5) := D.old ∪ ((univ \ D.X) \ D.added)
def outside (D : Data5) := 5 - D.X.card - D.added.card
def lineMass (D : Data5) := D.absent.card + D.mass
def depth (D : Data5) (lights : Finset Dir) (p : ℕ) :=
  max D.height (if D.X ⊆ lights then p+1-D.length else 0)
end Data5

def extract (A : Stair5) (J : ℕ) (u : V5) : Data5 :=
  ⟨supp u, fresh A u, inn A u, len u, min J (A.ht u), massD A u⟩

theorem extract_absent (A : Stair5) (J : ℕ) (u : V5) :
    (extract A J u).absent = miss A u := missing_eq A u

theorem extract_outside (A : Stair5) (J : ℕ) (u : V5) :
    (extract A J u).outside = (out A u).card := (fresh_card A u).symm

theorem extract_mass (A : Stair5) (J : ℕ) (u : V5) :
    (extract A J u).lineMass = A.mu u := by
  rw [Data5.lineMass,extract_absent,← miss_count,← mu_profile]
  rfl

theorem extract_depth (σ : Dir ≃ S.Gen) (p J : ℕ) (hu : u ∈ pts A) :
    (extract A J u).depth (small σ p) p = lower σ p J A u := by
  simp [Data5.depth,extract,lower,(mem_erase.mp hu).1]
  rfl

/-- Every condition here is on finite support data and bounded integers.
    No generator weights occur in the predicate. -/
structure InDomain (F : Family) (lights : Finset Dir) (p J upper : ℕ) (D : Data5) : Prop where
  support : D.X ∈ F
  freshAllowed : D.added ⊆ links F D.X
  oldAllowed : D.old ⊆ D.X
  heightCap : D.height ≤ J
  terminal : D.absent.card = 5 ↔ D.height = 0
  faceLinks : D.length = D.X.card → D.added = links F D.X
  faceHeight : D.length = D.X.card → ∀ Y ∈ F, D.X ⊆ Y → min J (Y.card - D.X.card) ≤ D.height
  heavy : p ≤ leastBig (univ \ lights) D.X D.length → D.length = p ∧ D.height = 0
  blocked : p ≤ D.length → p-1 ≤ leastBig (univ \ lights) D.X D.length →
    univ \ lights ⊆ D.absent
  feasibleMass : feasible D.X.card D.old.card D.length D.mass
  limit : Within upper D.X.card (D.length + D.height)

theorem in_domain (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (hw : ¬ S.WilfIneq) (hp : 0 < p) (hJ : 0 < J)
    (hm : 3 ≤ S.mult) (hm' : S.mult ≤ upper) (hs : Bounded A 4) (hu : u ∈ pts A) :
    InDomain (faces A) (small σ p) p J upper (extract A J u) := by
  obtain ⟨hn,ht⟩ := mem_erase.mp hu
  have hb := leastBig_le σ p u
  refine ⟨mem_image.mpr ⟨u,hu,rfl⟩,fresh_sub A u,inn_sub A u,min_le_left _ _,?_,
    fresh_face A,?_,?_,?_,mass_feasible A u,?_⟩
  · rw [extract_absent,← miss_count,terminal ht]
    change cap A u = 0 ↔ min J (A.ht u) = 0
    unfold cap
    omega
  · intro hl Y hy hx
    have hh := face_rise hx hy
    change Y.card - (supp u).card ≤ A.ht (indicator (supp u)) at hh
    rw [← face_word u hl] at hh
    exact min_le_min_left J hh
  · intro h
    obtain ⟨he,hz⟩ := heavy_terminal hA hp ht (h.trans hb)
    exact ⟨he,by simp [extract,hz]⟩
  · intro hl h
    rw [extract_absent]
    exact heavy_miss hA hp hl (h.trans hb)
  · have h := profile_restriction hA hw ht
    have hl := strict_cap hm (size_pos hn) (hs _ ht) h
    refine ⟨len u + A.ht u,Nat.add_le_add_left (min_le_right _ _) _,
      hl.trans_le hm',fun hv => (h hv).trans_le ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm')

end Wilf.Six
