module

public import Wilf.Six.Permute

/-!
Interval certificates for the two remaining cases. There are three
separate obligations. First the aggregate row inequality must be
proved for actual words. Second the pointwise comparison must hold
on the bounded domain. Third the interval has to cover the required
multiplicity and its two endpoint tests must be strict.
-/

@[expose] public section
open Finset
namespace Wilf.Six
open R29 NumSgp

structure Interval where
  p : ℕ
  F : Family
  light : Finset Dir
  lo : ℕ
  hi : ℕ
  height : ℕ
  scale : ℤ
  tangent : ℕ → ℤ
  stop : ℕ
  price : Data5 → ℤ
  mass : ℤ
  constant : ℤ

namespace Interval

def gain (C : Interval) (m : ℕ) : ℤ :=
  C.scale ^ 2 - 4*m*C.scale ^ 2 - m*(∑ j ∈ Ico 1 C.stop, C.tangent j ^ 2) +
    (C.mass * ((m : ℤ)-1) + C.constant)

def cost (C : Interval) (D : Data5) : ℤ :=
  2*C.scale^2*((D.lineMass : ℤ)*D.depth C.light C.p) +
    2*C.scale*creditAt C.tangent C.stop D.lineMass

def Tests (C : Interval) : Prop :=
  0 < C.height ∧ 0 < C.gain C.lo ∧ 0 < C.gain C.hi ∧
  ∀ D, InDomain C.F C.light C.p C.height C.hi D → C.price D ≤ C.cost D

def Rows (C : Interval) : Prop :=
  ∀ (S : NumSgp) (σ : Dir ≃ S.Gen) (A : Stair5) (e : Relabel),
    (∀ u, u ∈ A.T ↔ S.Can (upN σ u)) →
    C.lo ≤ S.mult → S.mult ≤ C.hi → 2*S.mult < S.cond →
    renameFamily e (faces A) = C.F → renameSet e (small σ C.p) = C.light →
    C.mass * ((S.mult : ℤ)-1) + C.constant ≤
      ∑ u ∈ pts A, C.price (renameData e (extract A C.height u))

theorem positive (C : Interval) (hc : C.Tests) {m : ℕ}
    (hl : C.lo ≤ m) (hr : m ≤ C.hi) : 0 < C.gain m := by
  let slope := C.mass - 4*C.scale ^ 2 - ∑ j ∈ Ico 1 C.stop, C.tangent j ^ 2
  obtain ⟨_,ha,hb,_⟩ := hc
  by_cases hs : 0 ≤ slope
  · have h := mul_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr hl)) hs
    unfold slope at h
    unfold gain at ha ⊢
    linarith only [ha,h]
  · have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Int.ofNat_le.mpr hr))
      (le_of_not_ge hs)
    unfold slope at h
    unfold gain at hb ⊢
    linarith only [hb,h]

theorem sound (C : Interval) (ht : C.Tests) (hr : C.Rows)
    {A : Stair5} {S : NumSgp} {σ : Dir ≃ S.Gen} (e : Relabel)
    (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u)) (hp : 0 < C.p) (hm : 3 ≤ S.mult)
    (hl : C.lo ≤ S.mult) (hu : S.mult ≤ C.hi) (hc : 2*S.mult < S.cond)
    (hs : Bounded A 4) (hf : renameFamily e (faces A) = C.F)
    (hb : renameSet e (small σ C.p) = C.light) : S.WilfIneq := by
  by_contra hw
  have hpoint (u : V5) (hu' : u ∈ pts A) :
      C.price (renameData e (extract A C.height u)) ≤
        localCost A C.scale C.tangent C.stop (lower σ C.p C.height A) u := by
    have hd := (in_domain hA hw hp ht.1 hm hu hs hu').rename e
    rw [hf,hb] at hd
    refine le_trans (ht.2.2.2 _ hd) (le_of_eq ?_)
    rw [cost,← hb,rename_mass,rename_depth,extract_mass,extract_depth σ _ _ hu']
    rfl
  have hsum := (hr S σ A e hA hl hu hc hf hb).trans (sum_le_sum hpoint)
  have he := integer_local hA _ (fun _ hz => lower_valid hA hp C.height hz)
    C.scale C.tangent C.stop
  have hg := C.positive ht hl hu
  unfold gain at hg
  have hh : 0 < margin S + 1 := by
    by_contra! h
    linarith only [hsum,he,hg,mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2*C.scale^2 by positivity) h]
  rw [WilfIneq,card_gen_eq σ,not_le] at hw
  unfold margin at hh
  omega

end Interval

/-- An empty light set with three-letter supports can be excluded
    separately by the short sumset estimate. -/
def Selected (p m : ℕ) (lights : Finset Dir) : Prop :=
  p ≠ 3 ∨ m < 41 ∨ lights.Nonempty

def Table (p a b : ℕ) : Prop :=
  ∀ F, FaceFamily F p → ∀ lights m, a ≤ m → m ≤ b → Selected p m lights →
    ∃ (C : Interval) (e : Relabel),
      C.p = p ∧ C.lo ≤ m ∧ m ≤ C.hi ∧ renameFamily e F = C.F ∧
      renameSet e lights = C.light ∧ C.Tests ∧ C.Rows

def ShortExclusion : Prop :=
  ∀ (S : NumSgp) (σ : Dir ≃ S.Gen) (A : Stair5),
    (∀ u, u ∈ A.T ↔ S.Can (upN σ u)) →
    41 ≤ S.mult → (∀ u ∈ A.T, len u ≤ 3) → False

theorem Table.implies_case {p a b : ℕ} (ht : Table p a b)
    (ha : 3 ≤ a) (hp : 0 < p) (hp' : p ≤ 4) (short : ShortExclusion) :
    RangeCase p a b := by
  intro S σ A hA hl hu hc hs hn
  have hsel : Selected p S.mult (small σ p) := by
    by_contra h
    unfold Selected at h
    push Not at h
    obtain ⟨rfl,hm,he⟩ := h
    apply short S σ A hA hm
    intro u hv
    by_contra! hlen
    have hb : 3 ≤ bigCount σ 3 u := by
      have hh := leastBig_le σ 3 u
      rw [he] at hh
      simp only [sdiff_empty,leastBig,subset_univ,↓reduceIte] at hh
      exact (le_of_lt hlen).trans hh
    exact (Nat.not_lt_of_le (heavy_bound hA (by decide) hv hb)) hlen
  obtain ⟨C,e,he,hlo,hhi,hf,hb,hc',hr⟩ :=
    ht (faces A) (face_family hs hn) _ _ hl hu hsel
  rw [← he] at hb hp
  exact C.sound hc' hr e hA hp (ha.trans hl) hlo hhi hc
    (fun u hv => (hs u hv).trans hp') hf hb

/-- The two tables and the short sumset exclusion suffice for the
    unrestricted statement. All three are explicit premises. -/
theorem plain_of_tables (short : ShortExclusion)
    (h₃ : Table 3 22 163) (h₄ : Table 4 57 304) :
    StatementCheck.Plain 6 :=
  wilf_six_plain_iff_remaining.mpr
    ⟨h₃.implies_case (by decide) (by decide) (by decide) short,
     h₄.implies_case (by decide) (by decide) (by decide) short⟩

end Wilf.Six
