module

public import Wilf.Six.Charge.Lanes
public import Wilf.Six.Charge.Normalization

/-! A sufficient parallel test using 768 signed integers per endpoint.
The scalar test remains the reference implementation. A replacement
may compute the two packed integers by linearity, but must establish
their exact values and the bound excluding cross-digit carries. -/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Lanes
open Scan Orbits

def margin (E : Entry) (f : Frame) (C : Packet) (X M : Letters) (top : Bool)
    (i : ℕ) : ℤ :=
  let l := i % 128
  let h := i / 128
  if X.card ≤ l ∧ l+h ≤ f.cap X.card ∧ admits E f X M l h then
    let D := Scan.profile X M l h
    delta E (support E) (light f) C.plan D (if top then highMass D else lowMass D)
  else 0

def Passed (g : ℕ → ℤ) := bounded 768 g ∧ nonnegative 768 (word 768 g) = true

def Batches (r : Record) : Prop :=
  ∀ X ∈ support r.1.1, ∀ M, added X M ⊆ links (support r.1.1) X →
    ∀ top, Passed (margin r.1.1 r.1.2 r.2 X M top)

theorem index_bound {s l h : ℕ} {f : Frame} (hh : h ≤ 5) (hv : l+h ≤ f.cap s) :
    l+128*h < 768 ∧ (l+128*h)%128 = l ∧ (l+128*h)/128 = h := by
  have he : f.cap s ≤ 127 := Nat.and_le_right
  omega

theorem batch_ok (r : Record) (hm : r ∈ records) (ht : Batches r) : Pointwise r := by
  obtain ⟨⟨E,f⟩,C⟩ := r
  have ho := Frame.fields (linked_ok (linked_of_record hm))
  have hs : safe E C.plan = true := by
    have he := List.all_eq_true.mp normal_all _ hm
    simp only [normal,Bool.and_eq_true] at he
    exact he.1
  intro F hf hF Y hy D hd
  have hx := support_sub hf hF hd.support
  have ha : added D.X D.absent ⊆ links (support E) D.X := by
    rw [added_eq hd]
    intro i hi
    have hh := mem_filter.mp (hd.freshAllowed hi)
    exact mem_filter.mpr ⟨hh.1,support_sub hf hF hh.2⟩
  have hlen := hd.feasibleMass.2.1
  have hn := ho.2.2.2.2.2 _ _ (card_pos.mpr (hf.nonempty _ hd.support))
    (hf.bound _ hd.support) hd.limit
  have hh : D.height ≤ 5 := hd.heightCap.trans ho.2.1.le
  obtain ⟨hi,hl,hj⟩ := index_bound hh hn
  have ok (top : Bool) : 0 ≤ delta E F Y C.plan D (if top then highMass D else lowMass D) := by
    have hp : Passed (margin E f C D.X D.absent top) := ht D.X hx D.absent ha top
    have hd' := nonnegative_ok rfl hp.1 hp.2 hi
    simp only [margin,hl,hj,hlen,hn,admitted hF hy hd,true_and,↓reduceIte,
      Scan.profile,Scan.old_eq hd,added_eq hd] at hd'
    exact hd'.trans (delta_le hf hF hs hy D _)
  exact ⟨ok false,ok true⟩

theorem six_of_batches (h : ∀ r ∈ records, Batches r) : StatementCheck.Plain 6 :=
  six_of_pointwise fun r hr => batch_ok r hr (h r hr)

end Wilf.Six.Charge.Lanes
