module

public import Wilf.Six.Counts
public import Wilf.Five.Build

/-!
For each residue, order the marked directions by the weight and the
lexicographic order of the associated word minus its marked letter.
Adding the all-ones vector to every key keeps every comparison in ℕ.
-/

@[expose] public section

namespace Wilf.Six
open R29 Finset NumSgp

variable {S : NumSgp} {σ : Dir ≃ S.Gen} {A : Stair5}

noncomputable def score (σ : Dir ≃ S.Gen) (u : V5) : ℕ ×ₗ Lex (S.Gen → ℕ) :=
  toLex (val (upN σ u), toLex (upN σ u))

theorem score_add (σ : Dir ≃ S.Gen) (u v : V5) :
    score σ (u + v) = score σ u + score σ v := by
  unfold score
  rw [show upN σ (u+v) = upN σ u + upN σ v from rfl, S.val_add]
  rfl

theorem score_injective (σ : Dir ≃ S.Gen) : Function.Injective (score σ) := by
  intro u v he
  have h : upN σ u = upN σ v := congrArg (fun z => ofLex (ofLex z).2) he
  simpa using congrArg (dnN σ) h

noncomputable def res (σ : Dir ≃ S.Gen) (u : V5) : ZMod S.mult := val (upN σ u)

theorem res_step (σ : Dir ≃ S.Gen) (u : V5) (i : Dir) :
    res σ (addLetter u i) = res σ u + ((σ i).val : ZMod S.mult) := by
  have h := StairN.wt_update (fun i => (σ i).val) u i (u i+1)
  rw [Nat.add_mul,one_mul] at h
  have e : StairN.wt (fun i => (σ i).val) (addLetter u i) =
      StairN.wt (fun i => (σ i).val) u + (σ i).val := by unfold addLetter; omega
  simp only [res,val_upN,e,Nat.cast_add]

theorem minimal (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u)) {u v : V5}
    (hu : u ∈ A.T) (he : res σ u = res σ v) : score σ u ≤ score σ v := by
  have h := (hA _).mp hu
  obtain ⟨w,t,hw,ht⟩ := S.exists_ap (S.val_mem (upN σ v))
  have ee : val (upN σ u) = w := by
    apply IsAp.inj h.1 hw
    have em := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    exact em.trans (by simp [Nat.ModEq,ht,Nat.add_mul_mod_self_right])
  apply Prod.Lex.le_iff.mpr
  change val (upN σ u) < val (upN σ v) ∨
    val (upN σ u) = val (upN σ v) ∧ toLex (upN σ u) ≤ toLex (upN σ v)
  rcases lt_or_eq_of_le (show val (upN σ u) ≤ val (upN σ v) by omega) with hl | hq
  · exact Or.inl hl
  · exact Or.inr ⟨hq,h.2 _ hq.symm⟩

def pad (i : Dir) : V5 := fun j => if j = i then 0 else 1

theorem pad_step (u : V5) (i j : Dir) :
    addLetter u i + (pad i + pad j) = (u + pad j) + 1 := by
  ext k
  by_cases hk : k = i <;> simp [addLetter,pad,hk] <;> omega

/-- A strictly earlier mark forces a missing direction at the later word. -/
theorem incompatible (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    {u v : V5} {i j : Dir} (hne : i ≠ j) (h0 : v j = 0)
    (he : res σ (addLetter v i) = res σ (addLetter u j))
    (hk : score σ (u + pad i) ≤ score σ (v + pad j)) :
    i ∈ miss A v := by
  refine mem_miss.mpr fun hv => ?_
  have h := minimal hA hv he
  have h' := add_le_add_left h (score σ (pad i + pad j))
  rw [← score_add, ← score_add, pad_step, add_comm (pad i), pad_step,
    score_add σ _ 1, score_add σ _ 1] at h'
  have eh := score_injective σ (le_antisymm hk (le_of_add_le_add_right h'))
  have := congrFun eh j
  simp [pad,Ne.symm hne,h0] at this


def selected (A : Stair5) (a : ℕ) (u : V5) (i : Dir) : Prop :=
  u i = 0 ∧ #((miss A u).erase i) < a

instance (A : Stair5) (a : ℕ) (u : V5) (i : Dir) : Decidable (selected A a u i) := by
  unfold selected
  infer_instance

def markIn (I : Finset Dir) (A : Stair5) (a : ℕ) (u : V5) (i : Dir) : Prop :=
  u i = 0 ∧ #((I ∩ miss A u).erase i) < a

instance (I : Finset Dir) (A : Stair5) (a : ℕ) (u : V5) (i : Dir) :
    Decidable (markIn I A a u i) := by
  unfold markIn
  infer_instance

/-- Each residue class receives at most one mark per missing direction,
    and at most `a` marks in total. -/
theorem rank_subset_total (I : Finset Dir) (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u)) (a : ℕ) :
    (∑ u ∈ A.T, #(I.filter (markIn I A a u))) ≤
      ∑ u ∈ A.T, min a #(I ∩ miss A u) := by
  classical
  let : NeZero S.mult := ⟨S.mult_pos.ne'⟩
  let f : ↥A.T → ZMod S.mult := fun u => res σ u
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩
    · intro u v e
      exact Subtype.ext (score_injective σ (le_antisymm
        (minimal hA u.property e) (minimal hA v.property e.symm)))
    · rw [Fintype.card_coe,ZMod.card,stairN_card hA]
  let e := (Equiv.ofBijective f hf).symm
  let Y : ZMod S.mult → V5 := fun x => (e x).val
  let p := fun i => ((σ i).val : ZMod S.mult)
  have hy (x) : Y x ∈ A.T := (e x).property
  have he (x) : res σ (Y x) = x := e.symm_apply_apply x
  have tr (g : V5 → ℕ) : ∑ u ∈ A.T, g u = ∑ x, g (Y x) := by
    rw [← sum_attach A.T g]
    exact (Equiv.sum_comp e (fun u => g u.val)).symm
  rw [tr (fun u => #(I.filter (markIn I A a u))),tr (fun u => min a #(I ∩ miss A u))]
  let B (x : ZMod S.mult) := I.filter fun i => markIn I A a (Y (x+p i)) i
  have remap : (∑ x, #(I.filter (markIn I A a (Y x)))) = ∑ x, #(B x) := by
    simp only [B,card_filter]
    rw [sum_comm, sum_comm (s := (univ : Finset (ZMod S.mult))) (t := I)]
    refine sum_congr rfl fun i _ => ?_
    exact (Equiv.sum_comp (Equiv.addRight (p i))
      (fun x => if markIn I A a (Y x) i then 1 else 0)).symm
  rw [remap]
  refine sum_le_sum fun x _ => ?_
  have info {i} (hi : i ∈ B x) : markIn I A a (Y (x+p i)) i := (mem_filter.mp hi).2
  refine le_min ?_ (card_le_card fun i hi => ?_)
  · rcases (B x).eq_empty_or_nonempty with hem | hn
    · simp [hem]
    obtain ⟨j,hj,hmax⟩ := (B x).exists_max_image
      (fun i => score σ (Y (x+p i) + pad i)) hn
    have sub : (B x).erase j ⊆ (I ∩ miss A (Y (x+p j))).erase j := by
      intro i hi
      obtain ⟨hne,hb⟩ := mem_erase.mp hi
      refine mem_erase.mpr ⟨hne, mem_inter.mpr ⟨(mem_filter.mp hb).1,
        incompatible hA hne (info hj).1 ?_ (hmax i hb)⟩⟩
      simp only [res_step,he,p]
      exact add_right_comm _ _ _
    have h := (card_le_card sub).trans_lt (info hj).2
    rw [card_erase_of_mem hj] at h
    omega
  · refine mem_inter.mpr ⟨(mem_filter.mp hi).1,mem_miss.mpr fun h => ?_⟩
    have heq : res σ (addLetter (Y x) i) = res σ (Y (x+p i)) := by
      simp only [res_step,he,p]
    have eq := score_injective σ (le_antisymm (minimal hA h heq) (minimal hA (hy _) heq.symm))
    have := congrFun eq i
    simp [addLetter,(info hi).1] at this


/-- Each residue class receives at most one mark per missing direction,
    and at most `a` marks in total. -/
theorem rank_total (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u)) (a : ℕ) :
    (∑ u ∈ A.T, #(univ.filter (selected A a u))) ≤
      ∑ u ∈ A.T, min a #(miss A u) := by
  have he (u) : markIn univ A a u = selected A a u := by
    funext i; simp [markIn,selected]
  simpa only [he,univ_inter] using rank_subset_total univ hA a

theorem selected_count (A : Stair5) (a : ℕ) (u : V5) :
    #(univ.filter (selected A a u)) =
      rankMarks a (suppSize u) (inn A u).card (out A u).card := by
  rw [rankMarks,miss_count]
  by_cases hl : #(miss A u) < a
  · have eq : univ.filter (selected A a u) = univ \ supp u := by
      ext i
      have hh := (card_le_card (erase_subset i (miss A u))).trans_lt hl
      simp [selected,hh]
    rw [eq,card_sdiff_of_subset (subset_univ _),size_supp,card_univ,Fintype.card_fin,
      ite_eq_left hl]
  rw [ite_eq_right hl]
  by_cases he : #(miss A u) = a
  · by_cases ha : a = 0
    · have h0 := card_eq_zero.mp (he.trans ha)
      simp [ha,selected,out,h0]
    have eq : univ.filter (selected A a u) = out A u := by
      ext i
      by_cases hi : i ∈ miss A u
      · have hh : #((miss A u).erase i) < a := by
          rw [card_erase_of_mem hi]; omega
        simp only [selected,mem_filter,mem_univ,true_and,hh,and_true,out,hi]
      · simp only [mem_filter,mem_univ,selected,erase_eq_of_notMem hi,he,
          lt_self_iff_false,and_false,out,hi,false_and]
    rw [eq, ite_eq_left he]
  · rw [ite_eq_right he,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro i hi
    have hh := (mem_filter.mp hi).2.2
    by_cases h : i ∈ miss A u
    · rw [card_erase_of_mem h] at hh
      omega
    · rw [erase_eq_of_notMem h] at hh
      omega

theorem rank_bound (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u)) (a : ℕ) (ha : 0 < a) :
    5 ≤ ∑ u ∈ pts A, rankVal a (suppSize u) (inn A u).card (out A u).card := by
  have hh := rank_total hA a
  simp only [selected_count] at hh
  have h : (0 : ℤ) ≤ ∑ u ∈ A.T, rankVal a (suppSize u) (inn A u).card (out A u).card := by
    simp only [rankVal,miss_count,sum_sub_distrib,← Nat.cast_sum]
    exact sub_nonneg.mpr (Int.ofNat_le.mpr hh)
  have he : rankVal a 0 0 0 = -5 := by simp [rankVal,rankMarks,ha]
  rw [← sum_erase_add _ _ A.zero] at h
  simp only [size_zero,inn_zero,out_zero,card_empty,he] at h
  unfold pts
  omega

/-- The order row on any subset of the alphabet. -/
def rankRow (A : Stair5) (I : Finset Dir) (a : ℕ) (u : V5) : ℤ :=
  let D := I ∩ miss A u
  (min a D.card : ℕ) - (↑(if D.card < a then (I \ supp u).card else
    if D.card = a then (D \ supp u).card else 0) : ℤ)

theorem marked_card (A : Stair5) (I : Finset Dir) (a : ℕ) (u : V5) :
    let D := I ∩ miss A u;
    #(I.filter (markIn I A a u)) = (if D.card < a then (I \ supp u).card else
      if D.card = a then (D \ supp u).card else 0) := by
  let D := I ∩ miss A u
  have eq : I.filter (markIn I A a u) =
      (if D.card < a then I \ supp u else if D.card = a then D \ supp u else ∅) := by
    ext i
    change i ∈ I.filter (fun j => u j = 0 ∧ #(D.erase j) < a) ↔ _
    by_cases h : i ∈ D
    · have hI := (mem_inter.mp h).1
      rw [mem_filter,card_erase_of_mem h]
      have hpos := card_pos.mpr (show D.Nonempty from ⟨i,h⟩)
      split_ifs <;> simp [hI,h] <;> omega
    · rw [mem_filter,erase_eq_of_notMem h]
      split_ifs <;> simp [h] <;> omega
  rw [eq]
  dsimp only
  unfold D
  split_ifs <;> rfl

theorem rank_subset_bound (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (I : Finset Dir) (a : ℕ) (ha : 0 < a) :
    (I.card : ℤ) ≤ ∑ u ∈ pts A, rankRow A I a u := by
  have hr := rank_subset_total I hA a
  simp only [marked_card] at hr
  have hb : (0 : ℤ) ≤ ∑ u ∈ A.T, rankRow A I a u := by
    simp only [rankRow,sum_sub_distrib,← Nat.cast_sum]
    exact sub_nonneg.mpr (Int.ofNat_le.mpr hr)
  have he : rankRow A I a 0 = -(I.card : ℤ) := by
    have hz : supp (0 : V5) = ∅ := by ext; simp
    simp [rankRow,hz,ha]
  rw [← sum_erase_add _ _ A.zero,he] at hb
  unfold pts
  omega

end Wilf.Six
