module

public import Wilf.Six.Weights
public import Wilf.Six.Box
public import Wilf.Six.Reduction

/-!
The integer certificate criterion for the remaining ranges. Tangents
may have arbitrary precision and use any finite number of layers.
The lower bound on each column can use generator weights in addition
to legal extensions.
-/

@[expose] public section
open Finset
namespace Wilf.Six
open R29 NumSgp

variable {A : Stair5} {S : NumSgp} {σ : Dir ≃ S.Gen}

noncomputable def lower (σ : Dir ≃ S.Gen) (p J : ℕ) (A : Stair5) (u : V5) :=
  max (min J (A.ht u))
    (if u ≠ 0 ∧ supp u ⊆ small σ p then p+1-len u else 0)

theorem lower_valid (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    {p : ℕ} (hp : 0 < p) (J : ℕ) {u : V5} (hu : u ∈ A.T) :
    lower σ p J A u ≤ S.d (weight σ u) := by
  refine max_le ((min_le_right _ _).trans (height_le_d hA hu)) ?_
  split
  next h => exact small_depth hp h.1 h.2
  next => exact Nat.zero_le _

/-- A layer estimate with a column bound that may exceed the height. -/
theorem local_dst (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (H : V5 → ℕ) (hH : ∀ u ∈ A.T, H u ≤ S.d (weight σ u)) (r : ℕ) :
    S.mult * (∑ u ∈ A.T, A.mu u * H u) + A.Ja r ≤
      A.Dst (fun i => (σ i).val) (S.cond + S.mult - 1) := by
  let M := S.cond + S.mult - 1
  let w := weight σ
  let ρ := fun u => (M - w u) % S.mult
  have hw : ∀ u ∈ A.T, StairN.wt (fun i => (σ i).val) u ≤ M :=
    fun _ hu => stairN_wt_le hA hu
  have hinj := (stairN_tile hA).inj
  have pt (u) (hu : u ∈ A.T) : S.mult * H u + ρ u ≤ M - w u := by
    refine StairN.le_of_mul_le ?_
    have ha := ((hA u).mp hu).1
    rw [val_upN] at ha
    have eq := S.d_formula ha
    change S.d (w u) * S.mult + w u = S.cond + (w u + S.rho) % S.mult at eq
    have h := Nat.mod_lt (w u + S.rho) S.mult_pos
    rw [mul_comm]
    refine le_trans (Nat.mul_le_mul_right _ (hH _ hu)) ?_
    change S.d (w u) * S.mult ≤ M - w u
    unfold M
    omega
  have hr : A.Ja r ≤ ∑ u ∈ A.T, A.mu u * ρ u := by
    have h (j : ℕ) (_hj : j ∈ Ico 1 r) :
        Stair.C2 (A.Ka j) ≤ ∑ u ∈ A.T, if j ≤ A.mu u then ρ u else 0 := by
      rw [← sum_filter]
      refine StairN.sum_ge_C2 _ _ fun u hu v hv e => ?_
      exact StairN.sub_mod_inj hw hinj (mem_filter.mp hu).1 (mem_filter.mp hv).1 e
    apply (sum_le_sum h).trans
    rw [sum_comm]
    refine sum_le_sum fun u _ => ?_
    rw [← sum_filter,sum_const,smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    have hs : (Ico 1 r).filter (fun j => j ≤ A.mu u) ⊆ Ico 1 (A.mu u + 1) :=
      fun j hj => mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp hj).1).1,
        Nat.lt_succ_of_le (mem_filter.mp hj).2⟩
    simpa using card_le_card hs
  refine (Nat.add_le_add_left hr _).trans ?_
  rw [A.dst_eq_sum_mu,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun u hu => ?_
  exact le_trans (le_of_eq (show S.mult * (A.mu u * H u) + A.mu u * ρ u =
    A.mu u * (S.mult * H u + ρ u) by ring)) (Nat.mul_le_mul_left _ (pt u hu))

noncomputable def margin (S : NumSgp) : ℤ := 6*(S.left.card : ℤ) - S.cond

theorem integer_dst (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (H : V5 → ℕ) (hH : ∀ u ∈ A.T, H u ≤ S.d (weight σ u)) (r : ℕ) :
    (S.mult : ℤ) * (∑ u ∈ A.T, (A.mu u : ℤ) * H u) + A.Ja r ≤
      S.mult * (margin S + 2*((S.mult : ℤ)-1)) := by
  have hh := local_dst hA H hH r
  have hi := (Nat.cast_le (α := ℝ)).mpr hh
  rw [exact_dst hA] at hi
  push_cast at hi
  unfold margin
  exact_mod_cast hi

def creditAt (X : ℕ → ℤ) (r b : ℕ) : ℤ :=
  ∑ j ∈ Ico 1 r, if j ≤ b then X j else 0

theorem credit_total (X : ℕ → ℤ) (r : ℕ) (A : Stair5) :
    (∑ u ∈ A.T, creditAt X r (A.mu u)) = ∑ j ∈ Ico 1 r, (A.Ka j : ℤ)*X j := by
  unfold creditAt
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem ka_total (r : ℕ) (A : Stair5) : (∑ j ∈ Ico 1 r, A.Ka j) ≤ 5*A.T.card := by
  rw [← A.sum_mu]
  simp only [StairN.Ka,card_filter]
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  rw [← card_filter]
  have sub : (Ico 1 r).filter (fun j => j ≤ A.mu u) ⊆ Ico 1 (A.mu u + 1) :=
    fun j hj => mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp hj).1).1,
      Nat.lt_succ_of_le (mem_filter.mp hj).2⟩
  simpa using card_le_card sub

theorem tangent (m U X : ℤ) (n : ℕ) :
    2*m*U*((n : ℤ)*X) ≤ 2*U^2*(Stair.C2 n : ℤ) + U^2*n + m^2*X^2 := by
  linarith only [sq_nonneg (U*(n : ℤ)-m*X),
    congrArg (U^2 * ·) (Stair.two_C2_int n)]

theorem tangent_total (A : Stair5) (m U : ℤ) (X : ℕ → ℤ) (r : ℕ) :
    2*m*U*(∑ u ∈ A.T, creditAt X r (A.mu u)) ≤
      2*U^2*A.Ja r + U^2*(5*A.T.card) + m^2*(∑ j ∈ Ico 1 r, X j ^ 2) := by
  have hh := sum_le_sum (s := Ico 1 r) (fun j _ => tangent m U (X j) (A.Ka j))
  simp only [sum_add_distrib,← mul_sum,← Nat.cast_sum] at hh
  have he : (↑(∑ j ∈ Ico 1 r, A.Ka j) : ℤ) ≤ 5*A.T.card := by
    exact_mod_cast ka_total r A
  rw [credit_total,StairN.Ja]
  linarith only [hh,mul_le_mul_of_nonneg_left he (sq_nonneg U)]

noncomputable def localCost (A : Stair5) (U : ℤ) (X : ℕ → ℤ) (r : ℕ)
    (H : V5 → ℕ) (u : V5) : ℤ :=
  2*U^2*((A.mu u : ℤ)*H u) + 2*U*creditAt X r (A.mu u)

/-- Exact scaled lower bound for the Wilf number plus one. -/
theorem integer_local (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (H : V5 → ℕ) (hH : ∀ u ∈ A.T, H u ≤ S.d (weight σ u))
    (U : ℤ) (X : ℕ → ℤ) (r : ℕ) :
    U^2 - 4*S.mult*U^2 - S.mult*(∑ j ∈ Ico 1 r, X j ^ 2) +
      (∑ u ∈ pts A, localCost A U X r H u) ≤ 2*U^2*(margin S + 1) := by
  have hz : localCost A U X r H 0 = 0 := by
    have hc : creditAt X r 0 = 0 := by
      exact sum_eq_zero fun j hj => ite_eq_right (not_le.mpr (mem_Ico.mp hj).1)
    simp [localCost,mu_zero,hc]
  rw [nz_sum hz]
  simp only [localCost,sum_add_distrib,← mul_sum]
  have ht := tangent_total A S.mult U X r
  rw [stairN_card hA] at ht
  have hd := integer_dst hA H hH r
  have hm : (0 : ℤ) < S.mult := by exact_mod_cast S.mult_pos
  apply le_of_mul_le_mul_left _ hm
  linarith only [ht,mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*U^2 by positivity)]

/-- A proof-producing certificate can have any row index type.
    The integer test is independent of how the rows were found. -/
theorem close_rows {ι : Type} (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (H : V5 → ℕ) (hH : ∀ u ∈ A.T, H u ≤ S.d (weight σ u))
    (U : ℤ) (X : ℕ → ℤ) (r : ℕ) (I : Finset ι)
    (row : ι → V5 → ℤ) (rhs : ι → ℤ) (price : ι → ℤ)
    (hrows : ∀ i ∈ I, price i * rhs i ≤ ∑ u ∈ pts A, price i * row i u)
    (hpoint : ∀ u ∈ pts A, (∑ i ∈ I, price i * row i u) ≤ localCost A U X r H u)
    (hpos : 0 < U^2 - 4*S.mult*U^2 - S.mult*(∑ j ∈ Ico 1 r, X j ^ 2) +
      ∑ i ∈ I, price i * rhs i) : S.WilfIneq := by
  have ht := sum_le_sum hrows
  rw [sum_comm] at ht
  have hp := ht.trans (sum_le_sum hpoint)
  have he := integer_local hA H hH U X r
  have hm : 0 < margin S + 1 := by
    by_contra! h
    linarith only [hp,he,hpos,mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2*U^2 by positivity) h]
  rw [WilfIneq,card_gen_eq σ]
  unfold margin at hm
  omega

end Wilf.Six
