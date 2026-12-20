module

public import Wilf.Six.Charge.Frames

/-!
For fixed support, missing letters, length and height, the edge
balance is affine in the mass of missing letters. The increments of
the credit are decreasing. It therefore suffices to check only the
two extreme feasible masses, including the cases of no missing
letter on the support and of all letters missing on the support.
-/

@[expose] public section
open Finset
namespace Wilf.Six.Charge
open R29

theorem interior (g : ℕ → ℤ)
    (h : ∀ i j, i ≤ j → g (j+1) - g j ≤ g (i+1) - g i)
    {a b d : ℕ} (ha : a ≤ d) (hb : d ≤ b) (hl : 0 ≤ g a) (hr : 0 ≤ g b) :
    0 ≤ g d := by
  by_cases hh : g d ≤ g (d+1)
  · suffices ∀ i, a ≤ i → i ≤ d → 0 ≤ g i from this _ ha le_rfl
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => hl
    | succ i hi ih =>
      intro he
      have := h i d (by omega)
      have := ih (by omega)
      omega
  · have aux : ∀ j, d ≤ j → g j ≤ g d := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih =>
        have := h d j hj
        omega
    exact hr.trans (aux b hb)

variable {E : Entry} {f : Frame}

theorem credit_step (E : Entry) (b : ℕ) :
    creditAt E.value (E.tangents.length+1) (b+1) -
      creditAt E.value (E.tangents.length+1) b = E.value (b+1) := by
  rw [creditAt,creditAt,← sum_sub_distrib]
  have hh (i : ℕ) :
      (if i ≤ b+1 then E.value i else 0) - (if i ≤ b then E.value i else 0) =
      if i = b+1 then E.value i else 0 := by split_ifs <;> simp_all <;> omega
  simp_rw [hh]
  rw [sum_ite_eq']
  by_cases h : b < E.tangents.length
  · rw [ite_eq_left (mem_Ico.mpr ⟨by omega,by omega⟩)]
  · have hv : E.value (b+1) = 0 := by
      simp [Entry.value,List.getElem?_eq_none (le_of_not_gt h)]
    simp [hv]

theorem decreasing (h : Frame.ok E f = true) {i j : ℕ} (hi : i ≤ j) :
    E.value (j+1) ≤ E.value (i+1) := by
  unfold Entry.value
  simp only [Nat.add_sub_cancel]
  rcases hi.eq_or_lt with rfl|hl
  · exact le_rfl
  by_cases hj : j < E.tangents.length
  · have hi' := hl.trans hj
    have hh := List.pairwise_iff_getElem.mp (Frame.fields h).2.2.2.2.1 i j hi' hj hl
    simp only [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hi',Option.getD_some]
    exact Int.ofNat_le.mpr hh
  · simp [List.getElem?_eq_none (le_of_not_gt hj)]

def massAt (D : Data5) (d : ℕ) := { D with mass := d }

theorem term_mass (D : Data5) (d J b : ℕ) (L : List Term) :
    Term.total J b L (massAt D d) = Term.total J b L D := by
  unfold Term.total
  congr 1

def delta (E : Entry) (F : Family) (Y : Letters) (B : Plan) (D : Data5) (d : ℕ) : ℤ :=
  (E.interval F Y (B.price E F)).cost (massAt D d) - B.price E F (massAt D d)

theorem delta_step (E : Entry) (F : Family) (Y : Letters) (B : Plan) (D : Data5) (d : ℕ) :
    delta E F Y B D (d+1) - delta E F Y B D d =
      2000000000000 * D.depth Y E.p +
      2000000 * E.value (D.absent.card+d+1) +
      B.schedule.old D.X D.length (prev E.height D.height) D.absent.card := by
  have hh := credit_step E (D.absent.card + d)
  simp only [delta,Interval.cost,Entry.interval,Plan.price,charge,balance,send,
    Data5.lineMass,term_mass]
  change (2*(1000000:ℤ)^2 * ((↑(D.absent.card+(d+1)) : ℤ)*D.depth Y E.p)
    + 2*1000000 * creditAt E.value (E.tangents.length+1) (D.absent.card+(d+1)) - _) - _ = _
  rw [← Nat.add_assoc,← hh]
  simp only [massAt,Data5.absent,Data5.depth,receive,Nat.cast_add,Nat.cast_one]
  ring!

def lowMass (D : Data5) := if D.old.card = D.X.card then D.length else D.old.card
def highMass (D : Data5) :=
  if D.old.card = 0 then 0 else D.length - D.X.card + D.old.card

theorem between {D : Data5} (h : feasible D.X.card D.old.card D.length D.mass) :
    lowMass D ≤ D.mass ∧ D.mass ≤ highMass D := by
  unfold feasible at h
  unfold lowMass highMass
  split_ifs <;> omega

theorem fits_of_extremes {F : Family} {Y : Letters} {B : Plan}
    (ho : Frame.ok E f = true)
    (hc : ∀ D, InDomain F Y E.p E.height E.hi D →
      0 ≤ delta E F Y B D (lowMass D) ∧ 0 ≤ delta E F Y B D (highMass D)) :
    Fits E F Y B := by
  intro D hd
  apply sub_nonneg.mp
  obtain ⟨hl,hr⟩ := between hd.feasibleMass
  exact interior (delta E F Y B D) (by
    intro i j hij
    rw [delta_step,delta_step]
    have := decreasing ho (Nat.add_le_add_left hij D.absent.card)
    omega) hl hr (hc D hd).1 (hc D hd).2

end Wilf.Six.Charge
