module

public import Wilf.Six.Charge.Records

/-! A support and a missing set determine both subsets in a profile.
The two generic certificates are tested on the full support complex.
For them the face conditions are deliberately omitted. The unsplit
certificates ignore the heavy-generator restrictions. -/

@[expose] public section
open Finset
namespace Wilf.Six.Charge
open Orbits R29

theorem linked_of_record {E : Entry} {f : Frame} {C : Packet}
    (h : ((E,f),C) ∈ records) : Linked E f := by
  have hh : (E,f) ∈ records.map Prod.fst := List.mem_map.mpr ⟨_,h,rfl⟩
  rw [headers] at hh
  exact List.mem_flatMap.mp hh

namespace Scan

def support (E : Entry) : Family :=
  ((range 32).image letters).filter fun X =>
    if E.family = 0 then 1 ≤ X.card ∧ X.card ≤ E.p
    else (target E.family).testBit (mask X) = true

def light (f : Frame) := letters f.choice.mask

variable {E : Entry} {f : Frame} {F : Family} {Y : Letters} {D : Data5} {B : Plan}

theorem mem_support (X : Letters) :
    X ∈ support E ↔ if E.family = 0 then 1 ≤ X.card ∧ X.card ≤ E.p
                    else (target E.family).testBit (mask X) = true := by
  have hx : X ∈ (range 32).image letters :=
    mem_image.mpr ⟨_,mem_range.mpr (mask_lt X),letters_mask X⟩
  rw [support,mem_filter,and_iff_right hx]

theorem support_eq (h : E.family ≠ 0 → Represents F (target E.family)) (he : E.family ≠ 0) :
    support E = F := by
  ext X
  rw [mem_support,ite_eq_right he,h he _ (mask_lt X),letters_mask]

theorem support_sub (hf : FaceFamily F E.p)
    (h : E.family ≠ 0 → Represents F (target E.family)) : F ⊆ support E := by
  by_cases he : E.family = 0
  · intro X hx
    rw [mem_support,ite_eq_left he]
    exact ⟨card_pos.mpr (hf.nonempty X hx),hf.bound X hx⟩
  rw [support_eq h he]

def simple : Term → Bool
  | .face X _ => X.card == 1
  | _ => true

def safe (E : Entry) (B : Plan) : Bool := !(E.family == 0) || B.terms.all simple

theorem floor_eq (hf : FaceFamily F E.p)
    (h : E.family ≠ 0 → Represents F (target E.family)) (hs : safe E B = true) :
    Term.floorSum (support E) E.hi B.terms = Term.floorSum F E.hi B.terms := by
  by_cases he : E.family = 0
  · simp only [safe,he,beq_self_eq_true,Bool.not_true,Bool.false_or,List.all_eq_true] at hs
    unfold Term.floorSum
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    have hh := hs t ht
    cases t with
    | face X w =>
      obtain ⟨i,rfl⟩ := card_eq_one.mp (beq_iff_eq.mp hh)
      simp [Term.lower,hf.singles i,support_sub hf h (hf.singles i)]
    | _ => rfl
  rw [support_eq h he]

theorem depth_le (hc : f.choice.permits Y) (D : Data5) (p : ℕ) :
    D.depth (light f) p ≤ D.depth Y p := by
  have hy : light f ⊆ Y := by
    rcases hc with h|rfl
    · have h0 : letters 32 = ∅ := by decide +kernel
      simp [light,h,h0]
    exact Subset.rfl
  unfold Data5.depth
  exact max_le_max le_rfl (by split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ |
    solve_by_elim [Subset.trans])

def added (X M : Letters) := (univ \ X) \ M

theorem old_eq (hd : InDomain F Y E.p E.height E.hi D) :
    D.X ∩ D.absent = D.old := by
  ext i
  have hi := @hd.oldAllowed i
  simp only [Data5.absent,mem_inter,mem_union,mem_sdiff,mem_univ,true_and]
  tauto

theorem added_eq (hd : InDomain F Y E.p E.height E.hi D) :
    added D.X D.absent = D.added := by
  ext i
  have hi := @hd.oldAllowed i
  have hj : i ∈ D.added → i ∉ D.X :=
    fun ha => (mem_sdiff.mp (mem_filter.mp (hd.freshAllowed ha)).1).2
  simp only [added,Data5.absent,mem_union,mem_sdiff,mem_univ,true_and]
  tauto

def faceMin (U : Family) (X : Letters) (J : ℕ) :=
  U.sup (fun Z => if X ⊆ Z then min J (Z.card-X.card) else 0)

def admits (E : Entry) (f : Frame) (X M : Letters) (l h : ℕ) : Prop :=
  (M.card = 5 ↔ h = 0) ∧
  (E.family ≠ 0 → l = X.card →
    added X M = links (support E) X ∧ faceMin (support E) X E.height ≤ h) ∧
  (f.choice.mask ≠ 32 →
    let big := univ \ light f
    let a := leastBig big X l
    (E.p ≤ a → l = E.p ∧ h = 0) ∧
    (E.p ≤ l → E.p-1 ≤ a → big ⊆ M))

instance (E : Entry) (f : Frame) (X M : Letters) (l h : ℕ) :
    Decidable (admits E f X M l h) := by unfold admits; infer_instance

theorem admitted (hF : E.family ≠ 0 → Represents F (target E.family))
    (hc : f.choice.permits Y) (hd : InDomain F Y E.p E.height E.hi D) :
    admits E f D.X D.absent D.length D.height := by
  refine ⟨hd.terminal,?_,?_⟩
  · intro he hl
    rw [support_eq hF he,added_eq hd]
    refine ⟨hd.faceLinks hl,Finset.sup_le ?_⟩
    intro Z hz
    split
    · exact hd.faceHeight hl Z hz ‹_›
    exact Nat.zero_le _
  · intro he
    have hh : Y = light f := hc.resolve_left he
    subst Y
    exact ⟨hd.heavy,hd.blocked⟩

end Scan
end Wilf.Six.Charge
