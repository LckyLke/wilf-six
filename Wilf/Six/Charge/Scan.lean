module

public import Wilf.Six.Charge.Window

/-!
A finite decision procedure for the remaining implication. The scanner
ranges over all supports and all missing sets by five-bit masks. The
proved ceilings bound the length loop. No symmetry of the proposed
prices or of the missing sets is required.
-/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Scan
open Orbits R29 Sumset

abbrev Test := Letters → Letters → ℕ → ℕ → Bool

def profile (X M : Letters) (l h : ℕ) : Data5 := ⟨X,added X M,X ∩ M,l,h,0⟩

def exactTest (E : Entry) (f : Frame) (B : Plan) : Test := fun X M l h =>
  let D := profile X M l h
  let g := delta E (support E) (light f) B D
  decide (0 ≤ g (lowMass D)) && decide (0 ≤ g (highMass D))

def sweep (E : Entry) (f : Frame) (test : Test) : Bool :=
  let U := support E
  loop 0 32 fun x =>
    let X := letters x
    !(decide (X ∈ U)) ||
      let s := X.card
      let n := f.cap s
      let a := links U X
      loop 0 32 fun m =>
        let M := letters m
        !(decide (added X M ⊆ a)) ||
          loop 0 (E.height+1) fun h =>
            loop s (n+1-s) fun l =>
              !(Nat.ble (l+h) n) || !(decide (admits E f X M l h)) || test X M l h

def check (r : Record) : Bool :=
  let E := r.1.1
  let f := r.1.2
  let B := r.2.plan
  safe E B && sweep E f (exactTest E f B)

variable {E : Entry} {f : Frame} {F : Family} {Y : Letters} {D : Data5} {B : Plan}

theorem sweep_ok {test : Test} (ht : sweep E f test = true) (ho : Frame.ok E f = true)
    (hf : FaceFamily F E.p) (hF : E.family ≠ 0 → Represents F (target E.family))
    (hc : f.choice.permits Y) (hd : InDomain F Y E.p E.height E.hi D) :
    test D.X D.absent D.length D.height = true := by
  have hx := support_sub hf hF hd.support
  have ha : added D.X D.absent ⊆ links (support E) D.X := by
    rw [added_eq hd]
    intro i hi
    have hh := mem_filter.mp (hd.freshAllowed hi)
    exact mem_filter.mpr ⟨hh.1,support_sub hf hF hh.2⟩
  have hh := hd.heightCap
  have hs : D.X.card ≤ D.length := hd.feasibleMass.2.1
  have hn := (Frame.fields ho).2.2.2.2.2 _ _ (card_pos.mpr (hf.nonempty _ hd.support))
    (hf.bound _ hd.support) hd.limit
  have ht₁ := loop_ok ht (i := mask D.X) (by omega) (mask_lt D.X)
  simp only [letters_mask,hx,decide_true,Bool.not_true,Bool.false_or] at ht₁
  have ht₂ := loop_ok ht₁ (i := mask D.absent) (by omega) (mask_lt D.absent)
  simp only [letters_mask,ha,decide_true,Bool.not_true,Bool.false_or] at ht₂
  have ht₃ := loop_ok ht₂ (i := D.height) (by omega) (by omega)
  have ht₄ := loop_ok ht₃ hs (by omega)
  simpa only [Nat.ble_eq.mpr hn,admitted hF hc hd,decide_true,Bool.not_true,
    Bool.false_or] using ht₄

theorem delta_le (hf : FaceFamily F E.p)
    (hF : E.family ≠ 0 → Represents F (target E.family)) (hs : safe E B = true)
    (hc : f.choice.permits Y) (D : Data5) (d : ℕ) :
    delta E (support E) (light f) B D d ≤ delta E F Y B D d := by
  simp only [delta,Interval.cost,Entry.interval,Plan.price,Plan.correction,floor_eq hf hF hs]
  refine sub_le_sub (add_le_add ?_ le_rfl) le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (depth_le hc _ _)) (by simp)

theorem check_ok (r : Record) (hm : r ∈ records) (ht : check r = true) : Pointwise r := by
  obtain ⟨⟨E,f⟩,C⟩ := r
  have ho := linked_ok (linked_of_record hm)
  simp only [check,Bool.and_eq_true] at ht
  intro F hf hF Y hy D hd
  have hh := sweep_ok ht.2 ho hf hF hy hd
  simp only [exactTest,profile,old_eq hd,added_eq hd,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact ⟨le_trans hh.1 (delta_le hf hF ht.1 hy D _),le_trans hh.2 (delta_le hf hF ht.1 hy D _)⟩

theorem six_of_scan (h : records.all check = true) : StatementCheck.Plain 6 :=
  six_of_pointwise fun r hr => check_ok r hr (List.all_eq_true.mp h r hr)

end Wilf.Six.Charge.Scan
