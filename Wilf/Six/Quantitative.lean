module

public import Wilf.Six.Cube
public import Wilf.Six.Support4Plan

/-!
The constant term of each certificate also gives an explicit bound
on the deficit. The two plans cover the cases with and without a
word containing all five letters.
-/

@[expose] public section
open Finset
namespace Wilf.Six
open R29 NumSgp

variable {A : Stair5} {S : NumSgp} {σ : Dir ≃ S.Gen}

theorem certificate_bound (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (hm : 16 ≤ S.mult) (C : Certificate A) :
    (∑ i ∈ C.rows, C.rhs i) ≤ 6*(S.left.card : ℝ) - S.cond + squares C.x/2 + 5/2 := by
  have hp : (0 : ℝ) < S.mult := by exact_mod_cast S.mult_pos
  have hcard := stairN_card hA
  have h₁ := price_bound A C
  have h₂ := distinct_bound A C.x (by rw [hcard]; exact_mod_cast hm)
  have h₃ := stairN_dst_ge_Ja hA 27
  rw [hcard] at h₁ h₂ h₃
  have h₄ := Nat.cast_le (α := ℝ) |>.mpr h₃
  rw [exact_dst hA, Nat.cast_add, Nat.cast_mul] at h₄
  have h₅ : (A.Q : ℝ) + (A.Ja 27 : ℝ) / S.mult ≤
      6 * (S.left.card : ℝ) - S.cond + 2*((S.mult : ℝ)-1) := by
    field_simp
    linarith only [h₄]
  linarith only [h₁,h₂,h₅]

theorem plan_bound (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (hm : 16 ≤ S.mult) {C : Plan} (ck : checked C = true)
    (hl : C.L 0 = 0) (hk : Bounded A C.kind)
    (hg : C.target ≤ ∑ u ∈ pts A, C.graph (profile A u))
    (hc : C.Margin S.mult) :
    S.WilfIneq ∧ C.rhs S.mult ≤
      20000000000 * (6 * (S.left.card : ℤ) - S.cond) + C.sq + 50000000000 := by
  have hr := rank_bound hA 2 (by decide)
  have ht : A.Tile (fun i => (σ i).val) A.T.card := by rw [stairN_card hA]; exact stairN_tile hA
  have hpoint : ∀ u ∈ pts A, C.Good (profile A u) :=
    fun u hu => valid ck hu (admissible hk (mem_erase.mp hu).2)
  let cert := supply A ht hr C hl hg hpoint (by rwa [stairN_card hA])
  refine ⟨integer_bound hA hm cert,?_⟩
  have h := certificate_bound hA hm cert
  change (∑ _i ∈ ({0} : Finset ℕ), (C.rhs A.T.card : ℝ) / 20000000000) ≤
    6 * (S.left.card : ℝ) - S.cond + squares C.xR/2 + 5/2 at h
  rw [sum_singleton,stairN_card hA,Plan.sq_eq] at h
  have h' : (C.rhs S.mult : ℝ) ≤
      20000000000 * (6 * (S.left.card : ℝ) - S.cond) + C.sq + 50000000000 := by
    linarith only [h]
  exact_mod_cast h'

theorem of_full (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (hm : 16 ≤ S.mult) (hf : (1 : V5) ∈ A.T) :
    S.WilfIneq ∧ S.mult + 103*S.cond ≤ 618*S.left.card + 102 := by
  have hs : Bounded A 5 := fun u _ => size_le u
  obtain ⟨hw,hb⟩ := plan_bound hA hm support5_checked rfl hs (cube_total hf)
    (support5.margin_mono (by decide +kernel) hm support5_margin)
  refine ⟨hw,?_⟩
  have he (m : ℕ) : support5.rhs m - support5.sq - 50000000000 =
      195431771 * (m : ℤ) - 19995999992 := by
    have hc : support5.rhs 1 - support5.sq - 50000000000 =
        195431771 - 19995999992 := by decide +kernel
    have ha : support5.mass = 195431771 := rfl
    unfold Plan.rhs at hc ⊢
    rw [ha] at hc ⊢
    rw [Nat.cast_one] at hc
    linarith only [hc]
  have hw' : S.cond ≤ 6*S.left.card := by rwa [WilfIneq, card_gen_eq σ] at hw
  have := he S.mult
  omega

theorem of_four (hA : ∀ u, u ∈ A.T ↔ S.Can (upN σ u))
    (hm : 305 ≤ S.mult) (hs : Bounded A 4) :
    S.WilfIneq ∧ S.mult + 4*S.cond ≤ 24*S.left.card + 308 := by
  obtain ⟨hw,hb⟩ := plan_bound hA (by omega) support4_checked rfl hs
    (zero_graph A rfl (fun _ _ _ => rfl))
    (support4.margin_mono (by decide +kernel) hm support4_margin)
  refine ⟨hw,?_⟩
  have he (m : ℕ) : support4.rhs m - support4.sq - 50000000000 =
      5803904455 * (m : ℤ) - 1789016352786 := by
    have hc : support4.rhs 1 - support4.sq - 50000000000 =
        5803904455 - 1789016352786 := by decide +kernel
    have ha : support4.mass = 5803904455 := rfl
    unfold Plan.rhs at hc ⊢
    rw [ha] at hc ⊢
    rw [Nat.cast_one] at hc
    linarith only [hc]
  have hw' : S.cond ≤ 6*S.left.card := by rwa [WilfIneq, card_gen_eq σ] at hw
  have := he S.mult
  omega

end Wilf.Six
