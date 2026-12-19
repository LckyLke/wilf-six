module

public import Wilf.Six.Triple

/-! Arithmetic data shared by all profiles of a certificate. An entry
contains the tangent integers, the mass multiplier and the pairs of
nonzero right-hand sides and their multipliers. Each endpoint test is
independent of how the local price function is implemented. -/

@[expose] public section
open Finset
namespace Wilf.Six

structure Entry where
  family : ℕ
  index : ℕ
  p : ℕ
  lo : ℕ
  hi : ℕ
  height : ℕ
  tangents : List ℕ
  mass : ℤ
  terms : List (ℤ × ℤ)
  /-- Bit x requests a proof for the light-letter subset encoded by x. -/
  palette : ℕ

namespace Entry

def value (E : Entry) (j : ℕ) : ℤ := E.tangents[j-1]?.getD 0

def energy (E : Entry) : ℕ → ℤ
  | 0 => 0
  | n+1 => E.energy n + E.value (n+1)^2

def offset (E : Entry) : ℤ := (E.terms.map (fun x => x.1 * x.2)).sum

def score (E : Entry) (m : ℕ) : ℤ :=
  1000000000000 - 4*m*1000000000000 - m*E.energy E.tangents.length +
    (E.mass * ((m : ℤ)-1) + E.offset)

def ok (E : Entry) : Bool :=
  decide (0 < E.height) && decide (E.lo ≤ E.hi) &&
    decide (0 < E.score E.lo) && decide (0 < E.score E.hi)

def interval (E : Entry) (F : Family) (light : Finset Dir) (price : Data5 → ℤ) : Interval :=
  ⟨E.p,F,light,E.lo,E.hi,E.height,1000000,E.value,E.tangents.length+1,price,E.mass,E.offset⟩

theorem energy_eq (E : Entry) (k : ℕ) :
    E.energy k = ∑ j ∈ Ico 1 (k+1), E.value j^2 := by
  induction k with
  | zero => simp [energy]
  | succ k ih => rw [energy,ih,sum_Ico_succ_top (by omega : 1 ≤ k+1)]

theorem score_eq (E : Entry) (F : Family) (light : Finset Dir)
    (price : Data5 → ℤ) (m : ℕ) :
    E.score m = (E.interval F light price).gain m := by
  rw [score,energy_eq]
  rfl

theorem tests {E : Entry} (h : E.ok = true)
    (F : Family) (light : Finset Dir) (price : Data5 → ℤ)
    (hLocal : ∀ D, InDomain F light E.p E.height E.hi D →
      price D ≤ (E.interval F light price).cost D) :
    (E.interval F light price).Tests := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1.1,?_,?_,hLocal⟩
  · rw [show (E.interval F light price).lo = E.lo from rfl,← score_eq]
    exact h.1.2
  · rw [show (E.interval F light price).hi = E.hi from rfl,← score_eq]
    exact h.2

end Entry

/-- The outstanding parts of a table once the scalar data have been
checked. The conditions require coverage, the actual row bounds and the
profile comparisons for the price chosen in each case. -/
def AssemblyFor (valid : Entry → Prop) (p a b : ℕ) : Prop :=
  ∀ F, FaceFamily F p → ∀ lights m, a ≤ m → m ≤ b → Selected p m lights →
    ∃ (E : Entry) (e : Relabel) (price : Data5 → ℤ),
      valid E ∧ E.p = p ∧ E.lo ≤ m ∧ m ≤ E.hi ∧
      (E.interval (renameFamily e F) (renameSet e lights) price).Rows ∧
      ∀ D, InDomain (renameFamily e F) (renameSet e lights) E.p E.height E.hi D →
        price D ≤ (E.interval (renameFamily e F) (renameSet e lights) price).cost D

theorem AssemblyFor.table {valid : Entry → Prop} {p a b : ℕ}
    (h : AssemblyFor valid p a b) (hcheck : ∀ E, valid E → E.ok = true) : Table p a b := by
  intro F hF lights m hlo hhi hsel
  obtain ⟨E,e,price,he,hp,hl,hu,hr,ht⟩ := h F hF lights m hlo hhi hsel
  exact ⟨E.interval (renameFamily e F) (renameSet e lights) price,
    e,hp,hl,hu,rfl,rfl,Entry.tests (hcheck E he) _ _ _ ht,hr⟩

end Wilf.Six
